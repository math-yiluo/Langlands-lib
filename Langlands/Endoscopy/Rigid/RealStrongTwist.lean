import Langlands.Endoscopy.Rigid.RealStrong
import Langlands.Endoscopy.Rigid.RealStrongSection
import Langlands.Endoscopy.Rigid.InvariantBijectionProof
import Langlands.Endoscopy.Rigid.InnerTwistExistence
import Langlands.Endoscopy.Rigid.QuotientMapSurjective
import Langlands.Endoscopy.Rigid.TorusKernelDivision

/-!
# Rigid inner twists of real groups and their strong real forms
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local ArchimedeanGalois
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

namespace RealStrong

/-- In a group, if `g` commutes with `x b`, then `x b = g x a⁻¹ (a b g⁻¹)`. -/
theorem conj_eq_of_comm {M : Type*} [Group M] {g x a b : M} (hc : g * (x * b) = x * b * g) :
    x * b = g * x * a⁻¹ * (a * b * g⁻¹) :=
  calc x * b = x * b * g * g⁻¹ := by group
    _ = g * (x * b) * g⁻¹ := by rw [hc]
    _ = _ := by group

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : UExtension F K} {e : F ≃+* ℝ} {s : (K ≃ₐ[F] K) → W.carrier} {y : U F K}

/-- For a section with `s(c)² = y`, a cocycle satisfies `z(s(c)) · c(z(s(c))) = z(y)`. -/
theorem cocycle_mul_smul {A : Type*} [Group A] [MulDistribMulAction (K ≃ₐ[F] K) A]
    (hps : ∀ σ, W.proj (s σ) = σ) (hy : W.incl y = s (conj e) * s (conj e))
    (c : Cocycle W.carrier A) :
    c.val (s (conj e)) * conj (K := K) e • c.val (s (conj e)) = c.val (W.incl y) := by
  rw [hy, c.property, W.smul_def, hps]

/-- **Part (1).** `δ_z = z(s(c)) ⋊ c` is a strong real form. -/
theorem isStrongRealForm_cocycle (hps : ∀ σ, W.proj (s σ) = σ)
    (hy : W.incl y = s (conj e) * s (conj e)) {G Z : GroupScheme (Spec (CommRingCat.of F))}
    {z : Z ⟶ G} (hz : IsCentral z) (t : RigidInnerTwist W G z) :
    IsStrongRealForm (conj e) (t.cocycle.val.val (s (conj e))) := by
  obtain ⟨-, φ, ⟨i, ψ, rfl⟩, hZ, hφ⟩ := t.cocycle.property
  have : Finite (LevelU i) := finite_levelU i
  unfold IsStrongRealForm
  rw [cocycle_mul_smul hps hy t.cocycle.val, hφ]
  exact ⟨pointSubgroup_le_center hz (hZ y), ψ.isOfFinOrder (isOfFinOrder_of_finite (levelProj i y))⟩

/-- **Part (2), injectivity.** An isomorphism of rigid inner twists with connected reductive
targets is determined by its element. -/
theorem hom_eq_of_element_eq (e : F ≃+* ℝ) {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}
    {t₁ t₂ : RigidInnerTwist W G z} (h₁ : IsConnectedReductive t₁.target)
    (h₂ : IsConnectedReductive t₂.target) (f f' : RigidInnerTwist.Iso t₁ t₂)
    (hel : f.element = f'.element) : f.hom = f'.hom := by
  have : IsAlgClosed K := isAlgClosed_of_real e
  have : CharZero F := e.toRingHom.charZero
  have := h₁.smooth
  have := h₁.isAffineHom
  have := h₂.isAffineHom
  have hpts : ∀ p : t₁.target.affinePoints (CommAlgCat.of F K),
      p ≫ f.hom.hom.hom.hom = p ≫ f'.hom.hom.hom.hom := by
    intro p
    obtain ⟨x, rfl⟩ := (isoPoints t₁.iso).surjective p
    have h := f.comm x
    have h' := f'.comm x
    rw [hel] at h
    exact h.symm.trans h'
  have hX := hom_ext_of_affinePoints K _ _ hpts
  apply Iso.ext
  ext : 2
  exact congrArg Over.Hom.left hX

/-- Two cocycles on `W` agree once they agree on `u` and at `s(c)`, for a section with
`s(1) = 1`. -/
theorem cocycle_ext {A : Type*} [Group A] [MulDistribMulAction (K ≃ₐ[F] K) A]
    (hs : Continuous s) (hps : ∀ σ, W.proj (s σ) = σ) (hs1 : s 1 = 1)
    (c₁ c₂ : Cocycle W.carrier A) (hu : ∀ x, c₁.val (W.incl x) = c₂.val (W.incl x))
    (hc : c₁.val (s (conj e)) = c₂.val (s (conj e))) (w : W.carrier) :
    c₁.val w = c₂.val w := by
  obtain ⟨ε, -, hε⟩ := W.exists_decomposition s hs hps
  have hval : ∀ c : Cocycle W.carrier A,
      c.val w = c.val (W.incl (ε w)) * c.val (s (W.proj w)) := fun c => by
    conv_lhs => rw [← hε w]
    rw [c.property, W.smul_def, W.proj_incl, one_smul]
  rw [hval c₁, hval c₂, hu]
  congr 1
  rcases eq_one_or_eq_conj e (W.proj w) with h | h
  · rw [h, hs1, cocycle_one, cocycle_one]
  · rw [h, hc]

variable (e) in
/-- **Part (2), surjectivity.** Every `g` with `x₂ = g x₁ c(g)⁻¹` is the element of an
isomorphism of rigid inner twists. -/
theorem exists_iso_of_strongRealForm (hs : Continuous s) (hps : ∀ σ, W.proj (s σ) = σ)
    (hs1 : s 1 = 1) (hy : W.incl y = s (conj e) * s (conj e))
    (hprim : ∀ n : ℕ+, IsPrimitiveRoot (RealU.coord e n y : K) n)
    {G Z : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) {z : Z ⟶ G}
    (hz : IsCentral z) (t₁ t₂ : RigidInnerTwist W G z) (g : G.affinePoints (CommAlgCat.of F K))
    (hg : t₂.cocycle.val.val (s (conj e)) =
      g * t₁.cocycle.val.val (s (conj e)) * (conj (K := K) e • g)⁻¹) :
    ∃ f : RigidInnerTwist.Iso t₁ t₂, f.element = g := by
  have : IsAlgClosed K := isAlgClosed_of_real e
  refine RigidInnerTwist.exists_iso_of_cocycle_eq hG g fun w => ?_
  set x₁ := t₁.cocycle.val.val (s (conj e))
  have hcen : ∀ (t : RigidInnerTwist W G z) (x : U F K),
      t.cocycle.val.val (W.incl x) ∈ Subgroup.center (G.affinePoints (CommAlgCat.of F K)) :=
    fun t x => pointSubgroup_le_center hz (restrictCocycle_mem W t.cocycle x)
  -- the restrictions of the two cocycles to `u` agree
  have hres : restrictCocycle W t₁.cocycle = restrictCocycle W t₂.cocycle := by
    refine RealU.algebraicHom_ext hprim (isAlgebraicHom_restrictCocycle W _)
      (isAlgebraicHom_restrictCocycle W _) ?_
    rw [restrictCocycle_apply, restrictCocycle_apply, ← cocycle_mul_smul hps hy,
      ← cocycle_mul_smul hps hy, hg]
    have hx₁ := hcen t₁ y
    rw [← cocycle_mul_smul hps hy] at hx₁
    rw [smul_mul', smul_mul', smul_inv', ← mul_smul, conj_mul_self, one_smul]
    exact conj_eq_of_comm (Subgroup.mem_center_iff.1 hx₁ g)
  -- the cocycle `w ↦ g z₁(w) w(g)⁻¹`
  let c : Cocycle W.carrier (G.affinePoints (CommAlgCat.of F K)) :=
    ⟨fun w => g * t₁.cocycle.val.val w * W.proj w • g⁻¹, fun v w => by
      beta_reduce
      rw [t₁.cocycle.val.property, map_mul, mul_smul]
      simp only [W.smul_def, smul_mul', smul_inv']
      group⟩
  have key := cocycle_ext (e := e) hs hps hs1 t₂.cocycle.val c (fun x => ?_) ?_ w
  · exact key
  · change t₂.cocycle.val.val (W.incl x) = g * t₁.cocycle.val.val (W.incl x) *
      W.proj (W.incl x) • g⁻¹
    rw [W.proj_incl, one_smul, ← restrictCocycle_apply, ← restrictCocycle_apply, ← hres]
    have hc := Subgroup.mem_center_iff.1 (hcen t₁ x) g
    rw [restrictCocycle_apply, hc, mul_inv_cancel_right]
  · change _ = g * t₁.cocycle.val.val (s (conj e)) * W.proj (s (conj e)) • g⁻¹
    rw [hps, hg, smul_inv']

/-- **Part (3), the cocycle.** A strong real form `x` whose square `x c(x)` lies in the image of
`z` on `K`-points is the value at `s(c)` of the cocycle of a rigid inner twist realized by `z`. -/
theorem exists_rigidInnerTwist_of_mem (hs : Continuous s) (hps : ∀ σ, W.proj (s σ) = σ)
    (hs1 : s 1 = 1) (hy : W.incl y = s (conj e) * s (conj e))
    (hprim : ∀ n : ℕ+, IsPrimitiveRoot (RealU.coord e n y : K) n)
    {G Z : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) {z : Z ⟶ G}
    [Mono z.hom.hom] (hZ : IsAffineHom Z.X.hom) (hz : IsCentral z)
    (x : G.affinePoints (CommAlgCat.of F K)) (hx : IsStrongRealForm (conj (K := K) e) x)
    (hc : x * conj (K := K) e • x ∈ pointSubgroup K z) :
    ∃ t : RigidInnerTwist W G z, IsConnectedReductive t.target ∧
      t.cocycle.val.val (s (conj e)) = x := by
  classical
  obtain ⟨hcen, hfin⟩ := hx
  have hcomm : x * conj (K := K) e • x = conj (K := K) e • x * x :=
    mul_left_cancel ((Subgroup.mem_center_iff.1 hcen x).trans (mul_assoc _ _ _))
  have hσc : conj (K := K) e • (x * conj (K := K) e • x) = x * conj (K := K) e • x := by
    rw [smul_mul', ← mul_smul, conj_mul_self, one_smul, hcomm]
  generalize hcdef : x * conj (K := K) e • x = c at hcen hfin hσc hc
  -- the homomorphism `φ : u → G(K)` through the level `(K/F, n)` sending `y` to `c`
  let N : ℕ+ := ⟨orderOf c, hfin.orderOf_pos⟩
  let j := RealU.level (K := K) e N
  have hgen : ∀ w : LevelU j, w ∈ Subgroup.zpowers (levelProj j y) := fun w => by
    obtain ⟨k, rfl⟩ := RealU.exists_eq_pow_of_level hprim N w
    exact Subgroup.npow_mem_zpowers _ k
  have hord : orderOf c ∣ orderOf (levelProj j y) := by
    rw [RealU.orderOf_levelProj hprim N]
    exact dvd_rfl
  let ψ : LevelU j →* G.affinePoints (CommAlgCat.of F K) := monoidHomOfForallMemZpowers hgen hord
  have hψ : ψ (levelProj j y) = c := monoidHomOfForallMemZpowers_apply_gen hgen hord
  let φ : U F K →* G.affinePoints (CommAlgCat.of F K) := ψ.comp (levelProj j)
  have hφpow : ∀ u, ∃ k : ℕ, φ u = c ^ k := fun u => by
    obtain ⟨k, hk⟩ := RealU.exists_eq_pow_of_level hprim N (levelProj j u)
    refine ⟨k, ?_⟩
    change ψ (levelProj j u) = c ^ k
    rw [hk, map_pow, hψ]
  have hφc : ∀ u, φ u ∈ Subgroup.center (G.affinePoints (CommAlgCat.of F K)) := fun u => by
    obtain ⟨k, hk⟩ := hφpow u
    rw [hk]
    exact Subgroup.pow_mem _ hcen k
  have hφZ : ∀ u, φ u ∈ pointSubgroup K z := fun u => by
    obtain ⟨k, hk⟩ := hφpow u
    rw [hk]
    exact Subgroup.pow_mem _ hc k
  have hφσ : ∀ (σ : K ≃ₐ[F] K) u, φ (σ • u) = σ • φ u := fun σ u => by
    rw [RealU.smul_eq_self e σ u]
    obtain ⟨k, hk⟩ := hφpow u
    rw [hk, smul_pow']
    rcases eq_one_or_eq_conj e σ with rfl | rfl
    · rw [one_smul]
    · rw [hσc]
  -- the factor set of `s` and the cochain `ζ` on `Γ`
  let ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K := fun σ τ =>
    if σ = conj e ∧ τ = conj e then y else 1
  have hne : (1 : K ≃ₐ[F] K) ≠ conj e := (conj_ne_one e).symm
  have hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹ := by
    intro σ τ
    rcases eq_one_or_eq_conj e σ with rfl | rfl <;>
      rcases eq_one_or_eq_conj e τ with rfl | rfl
    · simp [ξ, hne, hs1]
    · simp [ξ, hne, hs1]
    · simp [ξ, hne, hs1]
    · simp [ξ, conj_mul_self, hs1, hy]
  let ζ : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K) := fun τ => if τ = 1 then 1 else x
  have hφy : φ y = c := hψ
  have hζ : ∀ σ τ, ζ σ * σ • ζ τ * (ζ (σ * τ))⁻¹ = φ (ξ σ τ) := by
    intro σ τ
    rcases eq_one_or_eq_conj e σ with rfl | rfl <;>
      rcases eq_one_or_eq_conj e τ with rfl | rfl
    · simp [ζ, ξ, hne]
    · simp [ζ, ξ, hne, hne.symm]
    · simp [ζ, ξ, hne, hne.symm]
    · simp [ζ, ξ, hne.symm, conj_mul_self, hcdef, hφy]
  -- the rigid cocycle `w ↦ φ(ε(w)) ζ(proj w)`
  obtain ⟨ε, hεc, hε⟩ := W.exists_decomposition s hs hps
  let zc : Cocycle W.carrier (G.affinePoints (CommAlgCat.of F K)) :=
    ⟨fun w => φ (ε w) * ζ (W.proj w), W.cocycle_of_decomposition hps hξ hε φ hφc hφσ ζ hζ⟩
  have hrig : IsRigidCocycle W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K z) zc := by
    refine ⟨?_, φ, ⟨j, ψ, rfl⟩, hφZ, fun u => W.cocycle_of_decomposition_incl hξ hε φ ζ hζ u⟩
    have := discreteTopology_of_archimedean (K := K) (Or.inl ⟨e⟩)
    have hφe : IsLocallyConstant fun w => φ (ε w) := by
      have : (fun w => φ (ε w)) = ψ ∘ fun w => levelProj j (ε w) := rfl
      rw [this]
      exact ((IsLocallyConstant.iff_continuous _).mpr ((continuous_levelProj j).comp hεc)).comp _
    exact hφe.comp₂ ((IsLocallyConstant.of_discrete ζ).comp_continuous W.continuous_proj) (· * ·)
  obtain ⟨t, -, ht⟩ := exists_rigidInnerTwist_of_cocycle W hG.isAffineHom hZ hz ⟨zc, hrig⟩
  refine ⟨t, t.isConnectedReductive_target hG, ?_⟩
  rw [ht]
  change φ (ε (s (conj e))) * ζ (W.proj (s (conj e))) = x
  have hε1 : ε (s (conj e)) = 1 := by
    apply W.injective_incl
    have h := hε (s (conj e))
    rw [hps] at h
    rw [map_one]
    exact mul_right_cancel (h.trans (one_mul _).symm)
  rw [hε1, map_one, one_mul, hps]
  simp [ζ, hne.symm]

end RealStrong

end Langlands.Endoscopy.Rigid
