import Langlands.Endoscopy.Nonstandard.CorootOrbit
import Langlands.Endoscopy.Nonstandard.DiagonalIndex
import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The coroot index in rational coinvariants modulo the Levi -/

namespace Langlands.Endoscopy.Nonstandard

noncomputable section

open Submodule
open scoped Classical

private theorem extendValues {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    {v : ι → V} (hv : LinearIndependent ℚ v) (a : ι → ℚ) :
    ∃ f : V →ₗ[ℚ] ℚ, ∀ i, f (v i) = a i := by
  obtain ⟨f, hf⟩ := ((Module.Basis.span hv).constr ℚ a).exists_extend
  refine ⟨f, fun i => ?_⟩
  have hi := DFunLike.congr_fun hf ((Module.Basis.span hv) i)
  rw [Module.Basis.constr_basis, Module.Basis.span_apply] at hi
  exact hi

private theorem averageValues {Γ ι V : Type*} [Group Γ] [Finite Γ]
    [AddCommGroup V] [Module ℚ V] (σ : Γ → V ≃ₗ[ℚ] V)
    (hm : ∀ g h x, σ (g * h) x = σ g (σ h x)) (v : ι → V) (a : ι → ℚ)
    (f : V →ₗ[ℚ] ℚ) (hf : ∀ g i, f (σ g (v i)) = a i) :
    ∃ F : V →ₗ[ℚ] ℚ, (∀ g x, F (σ g x) = F x) ∧ ∀ i, F (v i) = a i := by
  let := Fintype.ofFinite Γ
  let F := ∑ g, f.comp (σ g).toLinearMap
  have hF (x : V) : F x = ∑ g, f (σ g x) := by simp [F, LinearMap.sum_apply]
  refine ⟨(Fintype.card Γ : ℚ)⁻¹ • F, ?_, ?_⟩
  · intro g x
    simp only [LinearMap.smul_apply, hF, ← hm]
    exact congrArg ((Fintype.card Γ : ℚ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulRight g) fun h => f (σ h x))
  · intro i
    have hn : (Fintype.card Γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [LinearMap.smul_apply, hF, hf, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn, one_smul]

private theorem killsSpan {D : BasedDatum} {S : Set D.I} (hs : SimpleCorootsSpan D S)
    (F : D.YQ →ₗ[ℚ] ℚ) (hF : ∀ i : D.simple, i.val ∈ S → F (ratMap D.Y (D.datum.coroot i)) = 0) :
    span ℚ (D.coroots S) ≤ LinearMap.ker F := by
  let f := (F.restrictScalars ℤ).comp (ratMap D.Y)
  have h : span ℤ (D.datum.coroot '' S) ≤ LinearMap.ker f := by
    rw [← hs]
    apply span_le.mpr
    rintro _ ⟨i, ⟨hi, hiS⟩, rfl⟩
    exact hF ⟨i, hi⟩ hiS
  apply span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact h (subset_span ⟨i, hi, rfl⟩)

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {Ω : Type*}

namespace SimpleCorootMatching

variable (m : SimpleCorootMatching M Ω)

private def vec (i : A.simple) : B.YQ := ratMap B.Y (B.datum.coroot (m.e i))

private def act (ρ : CommonAction ψ Γ) (g : Γ) : B.YQ ≃ₗ[ℚ] B.YQ :=
  (ρ.second g).coweightEquiv.symm.baseChange ℤ ℚ _ _

private theorem act_mul (ρ : CommonAction ψ Γ) (g h : Γ) (x : B.YQ) :
    act ρ (g * h) x = act ρ g (act ρ h x) := by
  unfold act
  rw [map_mul, RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin,
    LinearEquiv.trans_symm, LinearEquiv.baseChange_trans]
  rfl

private theorem act_vec (g : Γ) (i j : A.simple) (h : (ρ.first g).indexEquiv i = j.val) :
    act ρ g (m.vec i) = m.vec j := by
  have he := m.equivariant g i j h
  have hy : (ρ.second g).coweightEquiv.symm (B.datum.coroot (m.e i)) =
      B.datum.coroot (m.e j) := by
    rw [← he, LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
      RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]
  exact congrArg (ratMap B.Y) hy

private theorem liftValues (a : Ω → ℚ) (ha : ∀ u ∈ m.L, a u = 0) :
    ∃ F : (B.YQ ⧸ M.relations) →ₗ[ℚ] ℚ,
      ∀ i, F (M.relations.mkQ (m.vec i)) = a (m.orbit i) := by
  have hv : LinearIndependent ℚ m.vec :=
    (Module.Flat.linearIndependent_one_tmul (S := ℚ)
      B.base.linearIndepOn_coroot.linearIndependent).comp m.e m.e.injective
  obtain ⟨f, hf⟩ := extendValues hv (a ∘ m.orbit)
  have hf' (g : Γ) (i : A.simple) : f (act ρ g (m.vec i)) = a (m.orbit i) := by
    have hj : (ρ.first g).indexEquiv i ∈ A.simple :=
      (ρ.compat g).1.le ⟨i, i.property, rfl⟩
    let j : A.simple := ⟨_, hj⟩
    rw [m.act_vec g i j rfl, hf, Function.comp_apply, ← (m.sameOrbit i j).mpr ⟨g, rfl⟩]
  obtain ⟨F, hfix, hF⟩ := averageValues (act ρ) (act_mul ρ) m.vec (a ∘ m.orbit) f hf'
  have hker : M.relations ≤ LinearMap.ker F := by
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨g, y, rfl⟩
      change F (y - act ρ g y) = 0
      rw [map_sub, hfix, sub_self]
    · apply killsSpan m.leviSpan₂ F
      intro j
      obtain ⟨i, rfl⟩ := m.e.surjective j
      intro hi
      exact (hF i).trans (ha _ ((m.levi₂ i).mp hi))
  exact ⟨M.relations.liftQ F hker, fun i => hF i⟩

private def rep (u : Ω) : A.simple := (m.onto u).choose

private theorem orbit_rep (u : Ω) : m.orbit (m.rep u) = u := (m.onto u).choose_spec

private def orbitVec (u : ↥(m.Lᶜ)) : B.YQ ⧸ M.relations := M.relations.mkQ (m.vec (m.rep u))

private theorem independent [Fintype Ω] : LinearIndependent ℚ m.orbitVec := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc u
  let a : Ω → ℚ := fun t => if t = u.val then 1 else 0
  have ha (t : Ω) (ht : t ∈ m.L) : a t = 0 :=
    ite_eq_right (fun h : t = u.val => u.property (h ▸ ht))
  obtain ⟨F, hF⟩ := m.liftValues a ha
  have h (t : ↥(m.Lᶜ)) : F (m.orbitVec t) = if t = u then 1 else 0 := by
    rw [orbitVec, hF, orbit_rep]
    simp only [a, Subtype.val_inj]
  have he := congrArg F hc
  simp only [map_sum, map_smul, h, map_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  exact he

private theorem projected (i : A.simple) (u : ↥(m.Lᶜ)) (hi : m.orbit i = u.val) :
    M.relations.mkQ (m.vec i) = m.orbitVec u := by
  obtain ⟨g, hg⟩ := (m.sameOrbit i (m.rep u)).mp (hi.trans (m.orbit_rep u).symm)
  apply (Submodule.Quotient.eq M.relations).mpr
  exact mem_sup_left (subset_span ⟨g, m.vec i, by rw [← m.act_vec g i (m.rep u) hg]; rfl⟩)

private theorem projected_zero (i : A.simple) (hi : m.orbit i ∈ m.L) :
    M.relations.mkQ (m.vec i) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero M.relations).mpr
  exact mem_sup_right (subset_span ⟨m.e i, (m.levi₂ i).mpr hi, rfl⟩)

private theorem imageLattice {D : BasedDatum} (hs : SimpleCorootsSpan D Set.univ)
    (r : A.simple ≃ D.simple) (f : D.Y →ₗ[ℤ] (B.YQ ⧸ M.relations)) (b : Ω → ℚ)
    (hf : ∀ i, f (D.datum.coroot (r i)) = b (m.orbit i) • M.relations.mkQ (m.vec i)) :
    (span ℤ (D.datum.coroot '' Set.univ)).toAddSubgroup.map f.toAddMonoidHom =
      (span ℤ (Set.range fun u : ↥(m.Lᶜ) => b u • m.orbitVec u)).toAddSubgroup := by
  change ((span ℤ (D.datum.coroot '' Set.univ)).map f).toAddSubgroup = _
  rw [← hs, Set.inter_univ, map_span, Set.image_image]
  apply congrArg Submodule.toAddSubgroup
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨i, hi⟩ := r.surjective ⟨j, hj⟩
    change f (D.datum.coroot (⟨j, hj⟩ : D.simple)) ∈ span ℤ _
    rw [← hi, hf]
    by_cases h : m.orbit i ∈ m.L
    · rw [m.projected_zero i h, smul_zero]
      exact zero_mem _
    · rw [m.projected i ⟨_, h⟩ rfl]
      exact subset_span ⟨⟨_, h⟩, rfl⟩
  · apply span_le.mpr
    rintro _ ⟨u, rfl⟩
    refine subset_span ⟨r (m.rep u), (r (m.rep u)).property, ?_⟩
    dsimp only
    rw [hf, orbit_rep]
    rfl

private theorem firstImage : M.S₁ =
    (span ℤ (Set.range fun u : ↥(m.Lᶜ) => m.b u • m.orbitVec u)).toAddSubgroup := by
  let f := (M.relations.mkQ.restrictScalars ℤ).comp
    ((ψ.push.toLinearMap.restrictScalars ℤ).comp (ratMap A.Y))
  apply m.imageLattice m.fullSpan₁ (Equiv.refl _) f m.b
  intro i
  change M.relations.mkQ (ψ.push (ratMap A.Y (A.datum.coroot i))) = _
  rw [m.scale i, map_smul]
  rfl

private theorem secondImage : M.S₂ = (span ℤ (Set.range m.orbitVec)).toAddSubgroup := by
  let f := (M.relations.mkQ.restrictScalars ℤ).comp (ratMap B.Y)
  have h := m.imageLattice m.fullSpan₂ m.e f (fun _ => 1) (fun i => (one_smul ℚ _).symm)
  simpa only [one_smul] using! h

end SimpleCorootMatching

/-- The inverse relative index in the rational quotient counts the scale of each
omitted simple orbit once. -/
theorem quotientOrbitIndex [Fintype Ω] (m : SimpleCorootMatching M Ω) :
    QuotientOrbitIndexStatement m := by
  unfold QuotientOrbitIndexStatement
  rw [m.firstImage, m.secondImage]
  obtain ⟨hc, hi⟩ := diagonalIndex m.orbitVec m.independent (fun u => m.b u)
    (fun u => m.positive u)
  refine ⟨hc, ?_⟩
  rw [relativeIndex, inv_div]
  exact hi

end
end Langlands.Endoscopy.Nonstandard
