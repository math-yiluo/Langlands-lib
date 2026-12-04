import Langlands.Algebra.OrderedPBWSpanning
import Langlands.Representation.Archimedean.SpecialLinearHighestWeight
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCohomologyStatement

/-! # Irreducible representations with matching highest vectors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Algebra.UniversalEnveloping SpecialLinearWeights

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V W : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private def envelopingOrbit (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) :
    UniversalEnvelopingAlgebra ℂ L →ₗ[ℂ] V :=
  (LinearMap.applyₗ v).comp (UniversalEnvelopingAlgebra.lift ℂ ρ).toLinearMap

/-- The submodule spanned by the action of the enveloping algebra on a vector. -/
def cyclicLieSubmodule (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) : Submodule ℂ V :=
  LinearMap.range (envelopingOrbit ρ v)

theorem mem_cyclicLieSubmodule (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) :
    v ∈ cyclicLieSubmodule ρ v := by
  exact ⟨1, by simp [envelopingOrbit]⟩

theorem cyclicLieSubmodule_stable (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)
    (X : L) {u : V} (hu : u ∈ cyclicLieSubmodule ρ v) :
    ρ X u ∈ cyclicLieSubmodule ρ v := by
  obtain ⟨z, rfl⟩ := hu
  refine ⟨UniversalEnvelopingAlgebra.ι ℂ X * z, ?_⟩
  simp [envelopingOrbit, Module.End.mul_apply]

/-- For a vector with eigenvalue `lam`, ordered PBW shows that the cyclic submodule lies
in its line plus the eigenspaces of strictly smaller real eigenvalue. The generators
of nonnegative grade preserve the line. -/
theorem cyclicLieSubmodule_le_highestLine_sup
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) (H : L) (lam : ℂ)
    (hv : ρ H v = lam • v) {m : ℕ} (b : Module.Basis (Fin m) ℂ L)
    (grade : Fin m → ℝ) (hgrade : Monotone grade)
    (hbracket : ∀ i, ⁅H, b i⁆ = (grade i : ℂ) • b i)
    (hline : ∀ i, 0 ≤ grade i → ρ (b i) v ∈ Submodule.span ℂ {v}) :
    cyclicLieSubmodule ρ v ≤ Submodule.span ℂ {v} ⊔
      ⨆ μ ∈ {μ : ℂ | μ.re < lam.re}, (ρ H).eigenspace μ := by
  let S := Submodule.span ℂ {v}
  let T := ρ H
  let M := ⨆ μ ∈ {μ : ℂ | μ.re < lam.re}, T.eigenspace μ
  let φ := envelopingOrbit ρ v
  have hword_cons (i : Fin m) (l : List (Fin m)) :
      φ (basisWord b (i :: l)) = ρ (b i) (φ (basisWord b l)) := by
    simp [φ, envelopingOrbit, Module.End.mul_apply]
  have hnonneg (l : List (Fin m)) (hl : ∀ i ∈ l, 0 ≤ grade i) :
      φ (basisWord b l) ∈ S := by
    induction l with
    | nil => simp [φ, envelopingOrbit, S]
    | cons i l ih =>
      rw [hword_cons]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (ih fun j hj => hl j (by simp [hj]))
      rw [← hc, map_smul]
      exact S.smul_mem c (hline i (hl i (by simp)))
  have hshift (i : Fin m) (hi : grade i < 0) :
      S ⊔ M ≤ M.comap (ρ (b i)) := by
    have hrel : T * ρ (b i) - ρ (b i) * T = (grade i : ℂ) • ρ (b i) := by
      show ρ H * ρ (b i) - ρ (b i) * ρ H = _
      rw [map_lie_eq, hbracket, map_smul]
    have hmem (μ : ℂ) (hμ : μ.re ≤ lam.re) {y : V} (hy : T y = μ • y) :
        ρ (b i) y ∈ M := by
      have hlt : (μ + (grade i : ℂ)).re < lam.re := by
        rw [Complex.add_re, Complex.ofReal_re]
        linarith
      exact Submodule.mem_iSup_of_mem (μ + (grade i : ℂ))
        (Submodule.mem_iSup_of_mem hlt (Module.End.mem_eigenspace_iff.mpr (eigen_shift hrel hy)))
    apply sup_le
    · apply Submodule.span_le.mpr
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact hmem lam le_rfl hv
    · exact iSup₂_le fun μ hμ y hy => hmem μ (le_of_lt hμ) (Module.End.mem_eigenspace_iff.mp hy)
  have hword (l : List (Fin m)) (hl : l.Pairwise (· ≤ ·)) :
      φ (basisWord b l) ∈ S ⊔ M := by
    induction l with
    | nil => exact Submodule.mem_sup_left (hnonneg [] (by simp))
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.pairwise_cons.mp hl
      by_cases hg : 0 ≤ grade i
      · apply Submodule.mem_sup_left
        apply hnonneg
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hg
        · exact hg.trans (hgrade (hi j hj))
      · rw [hword_cons]
        exact Submodule.mem_sup_right (hshift i (lt_of_not_ge hg) (ih hl))
  rintro _ ⟨z, rfl⟩
  have h : Submodule.span ℂ (Set.range (orderedPBWMonomial b)) ≤ (S ⊔ M).comap φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, rfl⟩
    change φ (orderedPBWMonomial b e) ∈ S ⊔ M
    rw [← exponentWord_product b e]
    exact hword (exponentWord e) (exponentWord_pairwise e)
  exact h ((orderedPBWMonomial_span b).symm ▸ Submodule.mem_top)

/-- An eigenvector of the top weight in the cyclic submodule lies on the generating line. -/
theorem mem_highestLine_of_mem_cyclicLieSubmodule
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) {v u : V} (H : L) (lam : ℂ)
    (hv : ρ H v = lam • v) (hu : ρ H u = lam • u) (hmem : u ∈ cyclicLieSubmodule ρ v)
    {m : ℕ} (b : Module.Basis (Fin m) ℂ L) (grade : Fin m → ℝ) (hgrade : Monotone grade)
    (hbracket : ∀ i, ⁅H, b i⁆ = (grade i : ℂ) • b i)
    (hline : ∀ i, 0 ≤ grade i → ρ (b i) v ∈ Submodule.span ℂ {v}) :
    u ∈ Submodule.span ℂ {v} := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
    (cyclicLieSubmodule_le_highestLine_sup ρ v H lam hv b grade hgrade hbracket hline hmem)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hyeig : y ∈ (ρ H).eigenspace lam := by
    have he : y = u - c • v := by rw [← hxy]; abel
    rw [he, Module.End.mem_eigenspace_iff, map_sub, map_smul, hv, hu, smul_sub, smul_comm c lam]
  have hdisj := (Module.End.eigenspaces_iSupIndep (ρ H)).disjoint_biSup
    (y := {μ : ℂ | μ.re < lam.re}) (x := lam) (by simp)
  have hy0 : y = 0 := (Submodule.disjoint_def.mp hdisj) y hyeig hy
  rw [← hxy, hy0, add_zero]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

private def pairLieRepresentation (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W) : L →ₗ⁅ℂ⁆ Module.End ℂ (V × W) where
  toFun X := (ρ X).prodMap (σ X)
  map_add' X Y := by ext z <;> simp
  map_smul' c X := by ext z <;> simp
  map_lie' {X Y} := by
    rw [LieRing.of_associative_ring_bracket]
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · simp only [LinearMap.prodMap_apply, LinearMap.sub_apply, Module.End.mul_apply, Prod.fst_sub,
        LieHom.map_lie, LieRing.of_associative_ring_bracket]
    · simp only [LinearMap.prodMap_apply, LinearMap.sub_apply, Module.End.mul_apply, Prod.snd_sub,
        LieHom.map_lie, LieRing.of_associative_ring_bracket]

private theorem exists_intertwiner_of_stable_pair_submodule
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hρ : IsIrreducibleLieRepresentation ρ) (hσ : IsIrreducibleLieRepresentation σ)
    (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0)
    (N : Submodule ℂ (V × W)) (hN : ∀ X, ∀ z ∈ N, pairLieRepresentation ρ σ X z ∈ N)
    (hvw : (v, w) ∈ N) (hexcl : (0, w) ∉ N) :
    ∃ e : V ≃ₗ[ℂ] W, e v = w ∧ ∀ X u, e (ρ X u) = σ X (e u) := by
  let p : N →ₗ[ℂ] V := (LinearMap.fst ℂ V W).comp N.subtype
  have hp_inj : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    let K := N.comap (LinearMap.inr ℂ V W)
    have hKstab (X : L) (y : W) (hy : y ∈ K) : σ X y ∈ K := by
      change (0, σ X y) ∈ N
      simpa [pairLieRepresentation] using hN X (0, y) hy
    have hK : K = ⊥ := (hσ.2 K hKstab).resolve_right (fun hk => hexcl (by
      have hwK : w ∈ K := hk ▸ Submodule.mem_top
      exact hwK))
    have hu1 : u.val.1 = 0 := hu
    have hu2 : u.val.2 ∈ K := by
      change (0, u.val.2) ∈ N
      rw [← hu1]
      exact u.property
    rw [hK, Submodule.mem_bot] at hu2
    exact Subtype.ext (Prod.ext hu1 hu2)
  have hp_surj : Function.Surjective p := by
    have hp_stable (X : L) (z : V) (hz : z ∈ LinearMap.range p) :
        ρ X z ∈ LinearMap.range p := by
      obtain ⟨u, rfl⟩ := hz
      exact ⟨⟨pairLieRepresentation ρ σ X u.val, hN X u.val u.property⟩, rfl⟩
    have hvp : v ∈ LinearMap.range p := ⟨⟨(v, w), hvw⟩, rfl⟩
    exact LinearMap.range_eq_top.mp ((hρ.2 _ hp_stable).resolve_left fun h =>
      hv ((Submodule.mem_bot ℂ).mp (h ▸ hvp)))
  let ep := LinearEquiv.ofBijective p ⟨hp_inj, hp_surj⟩
  let f : V →ₗ[ℂ] W := ((LinearMap.snd ℂ V W).comp N.subtype).comp ep.symm.toLinearMap
  have hfv : f v = w := by
    change (ep.symm v).val.2 = w
    have he : ep (⟨(v, w), hvw⟩ : N) = v := rfl
    rw [← he, ep.symm_apply_apply]
  have hf (X : L) (u : V) : f (ρ X u) = σ X (f u) := by
    let y := ep.symm u
    let z : N := ⟨pairLieRepresentation ρ σ X y.val, hN X y.val y.property⟩
    have hye : y.val.1 = u := ep.apply_symm_apply u
    have hze : ep z = ρ X u := by
      change ρ X y.val.1 = ρ X u
      rw [hye]
    change (ep.symm (ρ X u)).val.2 = σ X y.val.2
    rw [← hze, ep.symm_apply_apply]
    rfl
  have hker_stable (X : L) (u : V) (hu : u ∈ LinearMap.ker f) :
      ρ X u ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.mp hu, map_zero]
  have hker : LinearMap.ker f = ⊥ := (hρ.2 _ hker_stable).resolve_right fun h =>
    hw (hfv.symm.trans (LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)))
  have hrange_stable (X : L) (z : W) (hz : z ∈ LinearMap.range f) :
      σ X z ∈ LinearMap.range f := by
    obtain ⟨u, rfl⟩ := hz
    exact ⟨ρ X u, hf X u⟩
  have hrange : LinearMap.range f = ⊤ := (hσ.2 _ hrange_stable).resolve_left fun h =>
    hw ((Submodule.mem_bot ℂ).mp (h ▸ (show w ∈ LinearMap.range f from ⟨v, hfv⟩)))
  exact ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩,
    hfv, hf⟩

/-- Irreducible representations with matching highest vectors are isomorphic. A chosen
ordered basis has real grades for `ad H`, and the nonnegative-grade generators act
by the same scalars on the two highest vectors. -/
theorem exists_intertwiner_of_matching_highest_vectors
    (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hρ : IsIrreducibleLieRepresentation ρ) (hσ : IsIrreducibleLieRepresentation σ)
    (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0)
    (H : L) (lam : ℂ) (hvH : ρ H v = lam • v) (hwH : σ H w = lam • w)
    {m : ℕ} (b : Module.Basis (Fin m) ℂ L) (grade : Fin m → ℝ) (hgrade : Monotone grade)
    (hbracket : ∀ i, ⁅H, b i⁆ = (grade i : ℂ) • b i)
    (hscalar : ∀ i, 0 ≤ grade i → ∃ c : ℂ, ρ (b i) v = c • v ∧ σ (b i) w = c • w) :
    ∃ e : V ≃ₗ[ℂ] W, e v = w ∧ ∀ X u, e (ρ X u) = σ X (e u) := by
  let τ := pairLieRepresentation ρ σ
  let N := cyclicLieSubmodule τ (v, w)
  have htop : τ H (v, w) = lam • ((v, w) : V × W) := Prod.ext hvH hwH
  have hline (i : Fin m) (hi : 0 ≤ grade i) : τ (b i) (v, w) ∈ Submodule.span ℂ {((v, w) : V × W)} := by
    obtain ⟨c, hcv, hcw⟩ := hscalar i hi
    exact Submodule.mem_span_singleton.mpr ⟨c, (Prod.ext hcv hcw).symm⟩
  refine exists_intertwiner_of_stable_pair_submodule ρ σ hρ hσ v w hv hw N
    (fun X z hz => cyclicLieSubmodule_stable τ (v, w) X hz) (mem_cyclicLieSubmodule τ (v, w)) ?_
  intro hm
  have he : τ H (0, w) = lam • ((0, w) : V × W) := Prod.ext (by simp [τ, pairLieRepresentation]) hwH
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (mem_highestLine_of_mem_cyclicLieSubmodule τ H lam htop he hm b grade hgrade hbracket hline)
  have hcv : c • v = 0 := congrArg Prod.fst hc
  have hcw : c • w = w := congrArg Prod.snd hc
  rcases smul_eq_zero.mp hcv with h | h
  · exact hw (by simpa [h] using hcw.symm)
  · exact hv h

end Langlands.Archimedean
