import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialGeneration
import Langlands.Geometry.Manifold.LinearLieGroup.SemisimpleConjugationCoordinates
import Langlands.Representation.RealReductive.LieAlgebra
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Maximal tori of compact linear groups

Let `𝔸` be a finite-dimensional real Banach algebra and `K ≤ 𝔸ˣ` a subgroup with an invariant
positive form `B` (`IsInvariantPositiveForm`: symmetric, positive definite, invariant under
conjugation by `K`, with skew-adjoint commutators from the Lie algebra of `K`). For a compact
subgroup `H ≤ K` with Lie algebra `𝔥 = lieSubmodule H` and a maximal commutative subspace `𝔱` of
`𝔥` (`IsMaximalCommutative`), this module proves:

* `exists_conj_mem_of_isCompact`: every `X ∈ 𝔥` has a conjugate `u X u⁻¹`, `u ∈ H`, in `𝔱`;
* `subset_expUnit_image_of_isCompact`: if `H` is connected, every element of `H` is `exp X` with
  `X ∈ 𝔥`;
* `exists_mem_expUnit_eq_of_commute`: if `H` is connected, an element of `H` commuting with every
  element of `𝔱` is `exp Y` with `Y ∈ 𝔱`.
-/

noncomputable section

open NormedSpace Set Filter Topology

set_option autoImplicit false

namespace Langlands.LinearLieGroup

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℝ 𝔸]

/-! ## Invariant forms and maximal commutative subspaces -/

/-- A symmetric positive definite bilinear form `B` on `𝔸` invariant under conjugation by the
subgroup `K` of `𝔸ˣ`, for which the commutator with an element of the Lie algebra of `K` is
skew-adjoint. -/
structure IsInvariantPositiveForm (K : Subgroup 𝔸ˣ) (B : LinearMap.BilinForm ℝ 𝔸) : Prop where
  /-- `B` is symmetric. -/
  symm : ∀ X Y, B X Y = B Y X
  /-- `B` is positive definite. -/
  pos : ∀ X, X ≠ 0 → 0 < B X X
  /-- Conjugation by an element of `K` preserves `B`. -/
  conj : ∀ u ∈ K, ∀ X Y, B ((u : 𝔸) * X * ↑u⁻¹) ((u : 𝔸) * Y * ↑u⁻¹) = B X Y
  /-- The commutator with an element of the Lie algebra of `K` is skew-adjoint for `B`. -/
  skew : ∀ Z ∈ lieAlgebra K, ∀ X Y, B (Z * X - X * Z) Y = -B X (Z * Y - Y * Z)

/-- The commutator map `X ↦ P X - X P`. -/
def commutatorMap (P : 𝔸) : 𝔸 →ₗ[ℝ] 𝔸 := LinearMap.mulLeft ℝ P - LinearMap.mulRight ℝ P

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem commutatorMap_apply (P X : 𝔸) : commutatorMap P X = P * X - X * P := rfl

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem commutatorMap_eq_zero_iff {P X : 𝔸} : commutatorMap P X = 0 ↔ Commute P X := by
  rw [commutatorMap_apply, sub_eq_zero]
  rfl

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem commutatorMap_add_smul (P Q X : 𝔸) (c : ℝ) :
    commutatorMap (P + c • Q) X = commutatorMap P X + c • commutatorMap Q X := by
  simp only [commutatorMap_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

omit [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem commutatorMap_commute {P Q : 𝔸} (hPQ : Commute P Q) (X : 𝔸) :
    commutatorMap P (commutatorMap Q X) = commutatorMap Q (commutatorMap P X) := by
  have h2 : X * Q * P = X * P * Q := by rw [mul_assoc, ← hPQ.eq, ← mul_assoc]
  simp only [commutatorMap_apply, mul_sub, sub_mul, ← mul_assoc]
  rw [hPQ.eq, h2]
  abel

/-- `𝔱` is a maximal commutative subspace of `𝔥`: its elements commute, and every element of
`𝔥` commuting with all of `𝔱` lies in `𝔱`. -/
structure IsMaximalCommutative (𝔥 𝔱 : Submodule ℝ 𝔸) : Prop where
  /-- `𝔱 ⊆ 𝔥`. -/
  le : 𝔱 ≤ 𝔥
  /-- The elements of `𝔱` commute. -/
  commute : ∀ X ∈ 𝔱, ∀ Y ∈ 𝔱, Commute X Y
  /-- An element of `𝔥` commuting with `𝔱` lies in `𝔱`. -/
  maximal : ∀ X ∈ 𝔥, (∀ Y ∈ 𝔱, Commute X Y) → X ∈ 𝔱

omit [CompleteSpace 𝔸] in
/-- **Existence of maximal commutative subspaces**: every subspace of `𝔸` contains one. -/
theorem exists_isMaximalCommutative (𝔥 : Submodule ℝ 𝔸) :
    ∃ 𝔱, IsMaximalCommutative 𝔥 𝔱 := by
  let S : Set (Submodule ℝ 𝔸) := {𝔱 | 𝔱 ≤ 𝔥 ∧ ∀ X ∈ 𝔱, ∀ Y ∈ 𝔱, Commute X Y}
  have hS : S.Nonempty := ⟨⊥, bot_le, fun X hX Y _ => by
    rw [Submodule.mem_bot] at hX; rw [hX]; exact Commute.zero_left Y⟩
  obtain ⟨𝔱, ⟨h𝔱le, h𝔱c⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule ℝ 𝔸)).has_min S hS
  refine ⟨𝔱, h𝔱le, h𝔱c, fun X hX hc => ?_⟩
  by_contra hX𝔱
  let 𝔱' := 𝔱 ⊔ Submodule.span ℝ {X}
  have hmem : ∀ Y ∈ 𝔱', ∃ T ∈ 𝔱, ∃ a : ℝ, Y = T + a • X := by
    intro Y hY
    obtain ⟨T, hT, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hY
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    exact ⟨T, hT, a, rfl⟩
  have h𝔱' : 𝔱' ∈ S := by
    refine ⟨sup_le h𝔱le ((Submodule.span_singleton_le_iff_mem _ _).mpr hX), ?_⟩
    intro Y hY Y' hY'
    obtain ⟨T, hT, a, rfl⟩ := hmem Y hY
    obtain ⟨T', hT', b, rfl⟩ := hmem Y' hY'
    refine Commute.add_left (Commute.add_right (h𝔱c T hT T' hT') ?_) (Commute.add_right ?_ ?_)
    · exact ((hc T hT).symm.smul_right b)
    · exact ((hc T' hT').smul_left a)
    · exact ((Commute.refl X).smul_left a).smul_right b
  have hlt : 𝔱 < 𝔱' := lt_of_le_of_ne le_sup_left fun he =>
    hX𝔱 (he ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self X))
  exact hmax 𝔱' h𝔱' hlt

/-! ## Regular elements of a commutative subspace -/

section Regular

variable {B : LinearMap.BilinForm ℝ 𝔸}

omit [CompleteSpace 𝔸] in
/-- For two commuting elements `P`, `Q` whose commutator maps are skew-adjoint for a positive
definite form, some `P + c Q` has its commutant inside that of `Q`: the vectors
`[Q, X_c]` attached to kernel vectors `X_c` of `ad (P + c Q)` are pairwise orthogonal for
distinct `c`. -/
theorem exists_commutatorMap_add_smul_ker_le (hpos : ∀ X, X ≠ 0 → 0 < B X X) {P Q : 𝔸}
    (hP : ∀ X Y, B (commutatorMap P X) Y = -B X (commutatorMap P Y))
    (hQ : ∀ X Y, B (commutatorMap Q X) Y = -B X (commutatorMap Q Y)) (hPQ : Commute P Q) :
    ∃ c : ℝ, ∀ X, commutatorMap (P + c • Q) X = 0 → commutatorMap Q X = 0 := by
  by_contra hcon
  push Not at hcon
  choose X hX hXQ using hcon
  -- orthogonality of the `[Q, X_c]`
  have horth : ∀ (c c' : ℝ), c ≠ c' → ∀ a b : 𝔸, commutatorMap (P + c • Q) a = 0 →
      commutatorMap (P + c' • Q) b = 0 → B (commutatorMap Q a) b = 0 := by
    intro c c' hcc' a b ha hb
    rw [commutatorMap_add_smul] at ha hb
    have ha' : commutatorMap P a = -(c • commutatorMap Q a) := eq_neg_of_add_eq_zero_left ha
    have hb' : commutatorMap P b = -(c' • commutatorMap Q b) := eq_neg_of_add_eq_zero_left hb
    have h1 := hP a b
    rw [ha', hb', map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, map_neg,
      map_smul, neg_neg] at h1
    have h2 := hQ a b
    rw [smul_eq_mul, smul_eq_mul, show B a (commutatorMap Q b) = -B (commutatorMap Q a) b by
      rw [h2, neg_neg]] at h1
    have h3 : (c' - c) * B (commutatorMap Q a) b = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hcc'.symm)
  have hinv : ∀ (c : ℝ) (a : 𝔸), commutatorMap (P + c • Q) a = 0 →
      commutatorMap (P + c • Q) (commutatorMap Q a) = 0 := by
    intro c a ha
    have hc : Commute (P + c • Q) Q := hPQ.add_left ((Commute.refl Q).smul_left c)
    rw [commutatorMap_commute hc, ha, map_zero]
  let n := Module.finrank ℝ 𝔸
  let v : Fin (n + 1) → 𝔸 := fun i => commutatorMap Q (X (i : ℕ))
  have hv₁ : B.iIsOrtho v := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    have hne : ((i : ℕ) : ℝ) ≠ ((j : ℕ) : ℝ) := by
      rw [Ne, Nat.cast_inj]; exact fun h => hij (Fin.ext h)
    exact horth _ _ hne _ _ (hX _) (hinv _ _ (hX _))
  have hv₂ : ∀ i, B (v i) (v i) ≠ 0 := fun i => (hpos _ (hXQ _)).ne'
  have hli := LinearMap.BilinForm.linearIndependent_of_iIsOrtho hv₁ hv₂
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

omit [CompleteSpace 𝔸] in
/-- **Regular elements**: a commutative subspace `𝔱` whose commutator maps are skew-adjoint for a
positive definite form contains an element `H₀` whose commutant is the common commutant of `𝔱`.
Minimize the dimension of the commutant over `𝔱`. -/
theorem exists_regular_of_commute (hpos : ∀ X, X ≠ 0 → 0 < B X X) (𝔱 : Submodule ℝ 𝔸)
    (h𝔱 : ∀ X ∈ 𝔱, ∀ Y ∈ 𝔱, Commute X Y)
    (hskew : ∀ T ∈ 𝔱, ∀ X Y, B (commutatorMap T X) Y = -B X (commutatorMap T Y)) :
    ∃ H₀ ∈ 𝔱, ∀ X, Commute H₀ X → ∀ T ∈ 𝔱, Commute T X := by
  classical
  have hex : ∃ n, ∃ H ∈ 𝔱, Module.finrank ℝ (LinearMap.ker (commutatorMap H)) = n :=
    ⟨_, 0, 𝔱.zero_mem, rfl⟩
  obtain ⟨H₀, hH₀, hn⟩ := Nat.find_spec hex
  have hmin : ∀ H ∈ 𝔱, Nat.find hex ≤ Module.finrank ℝ (LinearMap.ker (commutatorMap H)) :=
    fun H hH => Nat.find_min' hex ⟨H, hH, rfl⟩
  refine ⟨H₀, hH₀, fun X hX T hT => ?_⟩
  obtain ⟨c, hc⟩ := exists_commutatorMap_add_smul_ker_le hpos (hskew H₀ hH₀) (hskew T hT)
    (h𝔱 H₀ hH₀ T hT)
  have hle : LinearMap.ker (commutatorMap (H₀ + c • T)) ≤ LinearMap.ker (commutatorMap H₀) := by
    intro Y hY
    rw [LinearMap.mem_ker] at hY ⊢
    have hTY := hc Y hY
    rw [commutatorMap_add_smul, hTY, smul_zero, add_zero] at hY
    exact hY
  have heq : LinearMap.ker (commutatorMap (H₀ + c • T)) = LinearMap.ker (commutatorMap H₀) :=
    Submodule.eq_of_le_of_finrank_le hle
      (hn ▸ hmin _ (𝔱.add_mem hH₀ (𝔱.smul_mem c hT)))
  have hX' : X ∈ LinearMap.ker (commutatorMap (H₀ + c • T)) := by
    rw [heq, LinearMap.mem_ker, commutatorMap_eq_zero_iff]
    exact hX
  exact commutatorMap_eq_zero_iff.mp (hc X hX')

end Regular

/-! ## Conjugacy into a maximal commutative subspace -/

section Conjugacy

variable {K : Subgroup 𝔸ˣ} {B : LinearMap.BilinForm ℝ 𝔸}

/-- The Lie algebra of a closed subgroup is stable under conjugation by the subgroup. -/
theorem conj_mem_lieSubmodule {H : Subgroup 𝔸ˣ} (hH : IsClosed (H : Set 𝔸ˣ)) {u : 𝔸ˣ}
    (hu : u ∈ H) {X : 𝔸} (hX : X ∈ lieSubmodule H hH) :
    (u : 𝔸) * X * ↑u⁻¹ ∈ lieSubmodule H hH := by
  have := ((isExpLieAlgebra_of_isClosed H hH).adjoint ⟨u, hu⟩ ⟨X, hX⟩).2
  rwa [IsExpLieAlgebra.adjoint_val] at this

omit [FiniteDimensional ℝ 𝔸] in
/-- The derivative at `0` of `t ↦ exp (t Z) X exp (-t Z)` is `Z X - X Z`. -/
theorem hasDerivAt_exp_conj (Z X : 𝔸) :
    HasDerivAt (fun t : ℝ => exp (t • Z) * X * exp (-(t • Z))) (Z * X - X * Z) 0 := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z 0
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Z) 0
  have h3 := (h1.mul_const X).mul h2
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at h3
  have he : (fun t : ℝ => exp (t • Z) * X * exp (-(t • Z))) =
      (fun t : ℝ => exp (t • Z) * X) * fun t : ℝ => exp (t • -Z) := by
    funext t; simp only [Pi.mul_apply, smul_neg]
  rw [he]
  convert h3 using 1
  noncomm_ring

/-- **Conjugacy into a maximal commutative subspace** (Hunt's argument). Let `H ≤ K` be a compact
subgroup and `𝔱` a maximal commutative subspace of its Lie algebra `𝔥`. Every `X ∈ 𝔥` has a
conjugate `u X u⁻¹` (`u ∈ H`) in `𝔱`: choose a regular `H₀ ∈ 𝔱` and maximize
`u ↦ B (u X u⁻¹, H₀)` over `H`; at a maximum `X'` the derivative `B ([Z, X'], H₀)` vanishes for
every `Z ∈ 𝔥`, and `Z = [X', H₀]` gives `B (Z, Z) = 0`, so `X'` commutes with `H₀`. -/
theorem exists_conj_mem_of_isCompact (hB : IsInvariantPositiveForm K B) {H : Subgroup 𝔸ˣ}
    (hHK : H ≤ K) (hHc : IsCompact (H : Set 𝔸ˣ)) {𝔱 : Submodule ℝ 𝔸}
    (h𝔱 : IsMaximalCommutative (lieSubmodule H hHc.isClosed) 𝔱) {X : 𝔸}
    (hX : X ∈ lieSubmodule H hHc.isClosed) : ∃ u ∈ H, (u : 𝔸) * X * ↑u⁻¹ ∈ 𝔱 := by
  set 𝔥 := lieSubmodule H hHc.isClosed
  have hskew : ∀ Z ∈ 𝔥, ∀ X Y, B (commutatorMap Z X) Y = -B X (commutatorMap Z Y) :=
    fun Z hZ => hB.skew Z (fun t => hHK (hZ t))
  obtain ⟨H₀, hH₀, hreg⟩ := exists_regular_of_commute hB.pos 𝔱 h𝔱.commute
    (fun T hT => hskew T (h𝔱.le hT))
  let L : 𝔸 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (B.flip H₀)
  have hL : ∀ Y, L Y = B Y H₀ := fun Y => rfl
  let f : 𝔸ˣ → ℝ := fun u => L ((u : 𝔸) * X * ↑u⁻¹)
  have hf : Continuous f :=
    L.continuous.comp ((Units.continuous_val.mul continuous_const).mul Units.continuous_coe_inv)
  obtain ⟨u₀, hu₀, hmax⟩ := hHc.exists_isMaxOn ⟨1, H.one_mem⟩ hf.continuousOn
  refine ⟨u₀, hu₀, ?_⟩
  set X' := (u₀ : 𝔸) * X * ↑u₀⁻¹ with hX'
  have hX'𝔥 : X' ∈ 𝔥 := conj_mem_lieSubmodule _ hu₀ hX
  have hderiv : ∀ Z ∈ 𝔥, B (Z * X' - X' * Z) H₀ = 0 := by
    intro Z hZ
    let g : ℝ → ℝ := fun t => f (expUnit 𝔸 (t • Z) * u₀)
    have hg : g = fun t : ℝ => L (exp (t • Z) * X' * exp (-(t • Z))) := by
      funext t
      simp only [g, f, X', Units.val_mul, mul_inv_rev, coe_expUnit, coe_expUnit_inv, mul_assoc]
    have hgd : HasDerivAt g (L (Z * X' - X' * Z)) 0 := by
      rw [hg]
      exact L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_conj Z X')
    have hloc : IsLocalMax g 0 := by
      filter_upwards with t
      have h1 : f (expUnit 𝔸 (t • Z) * u₀) ≤ f u₀ := hmax (H.mul_mem (hZ t) hu₀)
      have h0 : expUnit 𝔸 ((0 : ℝ) • Z) * u₀ = u₀ := by
        ext; simp
      change f (expUnit 𝔸 (t • Z) * u₀) ≤ f (expUnit 𝔸 ((0 : ℝ) • Z) * u₀)
      rw [h0]; exact h1
    rw [← hL]; exact hloc.hasDerivAt_eq_zero hgd
  set W := X' * H₀ - H₀ * X' with hW
  have hWmem : W ∈ 𝔥 := Langlands.RealReductive.mul_sub_mul_mem_lieSubmodule _ hX'𝔥 (h𝔱.le hH₀)
  have h1 := hderiv W hWmem
  have h2 := hskew X' hX'𝔥 W H₀
  have h3 : W * X' - X' * W = -commutatorMap X' W := by
    rw [commutatorMap_apply]; abel
  rw [h3, map_neg, LinearMap.neg_apply, h2, neg_neg] at h1
  have hW0 : W = 0 := by
    by_contra hne
    have := hB.pos W hne
    rw [← commutatorMap_apply] at hW
    rw [hW] at this h1
    linarith
  have hc : Commute H₀ X' := (sub_eq_zero.mp hW0).symm
  exact h𝔱.maximal X' hX'𝔥 fun Y hY => (hreg X' hc Y hY).symm

end Conjugacy

/-! ## The exponential subgroup of a maximal commutative subspace -/

section ExpSubgroup

omit [FiniteDimensional ℝ 𝔸] in
/-- An element commuting with `exp (t Y)` for every real `t` commutes with `Y`: compare the
derivatives at `0` of `t ↦ a exp (t Y)` and `t ↦ exp (t Y) a`. -/
theorem commute_of_forall_commute_exp {a Y : 𝔸} (h : ∀ t : ℝ, Commute a (exp (t • Y))) :
    Commute a Y := by
  have h1 : HasDerivAt (fun t : ℝ => a * exp (t • Y)) (a * Y) 0 := by
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y 0).const_mul a
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => a * exp (t • Y)) (Y * a) 0 := by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0).mul_const a
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (h t).eq)
  exact h1.unique h2

omit [FiniteDimensional ℝ 𝔸] in
/-- `exp (X + Y) = exp X exp Y` as units, for commuting `X`, `Y`. -/
theorem expUnit_add_of_commute {X Y : 𝔸} (h : Commute X Y) :
    expUnit 𝔸 (X + Y) = expUnit 𝔸 X * expUnit 𝔸 Y := by
  ext
  simp only [coe_expUnit, Units.val_mul, exp_add_of_commute' h]

/-- The exponentials of a commutative subspace `𝔱` form a subgroup of `𝔸ˣ`. -/
def expSubgroup (𝔱 : Submodule ℝ 𝔸) (h𝔱 : ∀ X ∈ 𝔱, ∀ Y ∈ 𝔱, Commute X Y) : Subgroup 𝔸ˣ where
  carrier := expUnit 𝔸 '' 𝔱
  mul_mem' := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    exact ⟨X + Y, 𝔱.add_mem hX hY, expUnit_add_of_commute (h𝔱 X hX Y hY)⟩
  one_mem' := ⟨0, 𝔱.zero_mem, by ext; simp⟩
  inv_mem' := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨-X, 𝔱.neg_mem hX, by ext; simp⟩

omit [FiniteDimensional ℝ 𝔸] in
theorem mem_expSubgroup {𝔱 : Submodule ℝ 𝔸} {h𝔱 : ∀ X ∈ 𝔱, ∀ Y ∈ 𝔱, Commute X Y} {u : 𝔸ˣ} :
    u ∈ expSubgroup 𝔱 h𝔱 ↔ ∃ X ∈ 𝔱, expUnit 𝔸 X = u := Iff.rfl

/-- **The exponentials of a maximal commutative subspace form a closed subgroup.** Let `𝔱` be a
maximal commutative subspace of the Lie algebra of a closed subgroup `H`. The closure `T̄` of
`T = exp 𝔱` is commutative and lies in `H`, so its Lie algebra commutes with `𝔱` and lies in `𝔱`;
hence `T` contains a neighbourhood of `1` in `T̄`, and `T` is closed. -/
theorem isClosed_expSubgroup {H : Subgroup 𝔸ˣ} (hH : IsClosed (H : Set 𝔸ˣ)) {𝔱 : Submodule ℝ 𝔸}
    (h𝔱 : IsMaximalCommutative (lieSubmodule H hH) 𝔱) :
    IsClosed (expSubgroup 𝔱 h𝔱.commute : Set 𝔸ˣ) := by
  set T := expSubgroup 𝔱 h𝔱.commute
  set Tb := T.topologicalClosure
  have hTb : IsClosed (Tb : Set 𝔸ˣ) := T.isClosed_topologicalClosure
  have hTH : T ≤ H := by
    rintro _ ⟨X, hX, rfl⟩
    simpa using h𝔱.le hX 1
  have hTbH : Tb ≤ H := T.topologicalClosure_minimal hTH hH
  have hcomm : ∀ a ∈ Tb, ∀ b ∈ Tb, a * b = b * a := by
    have hs : ∀ x y : T, x * y = y * x := by
      rintro ⟨_, X, hX, rfl⟩ ⟨_, Y, hY, rfl⟩
      apply Subtype.ext
      change expUnit 𝔸 X * expUnit 𝔸 Y = expUnit 𝔸 Y * expUnit 𝔸 X
      rw [← expUnit_add_of_commute (h𝔱.commute X hX Y hY),
        ← expUnit_add_of_commute (h𝔱.commute Y hY X hX), add_comm]
    have : IsMulCommutative T := ⟨⟨hs⟩⟩
    intro a ha b hb
    exact congrArg Subtype.val
      ((Subgroup.isMulCommutative_topologicalClosure T).is_comm.comm (⟨a, ha⟩ : Tb) ⟨b, hb⟩)
  have hlie : lieSubmodule Tb hTb ≤ 𝔱 := by
    intro Y hY
    refine h𝔱.maximal Y (fun t => hTbH (hY t)) fun X hX => ?_
    have h1 : ∀ s t : ℝ, Commute (exp (t • X)) (exp (s • Y)) := by
      intro s t
      have := congrArg Units.val (hcomm _ (T.le_topologicalClosure
        (⟨t • X, 𝔱.smul_mem t hX, rfl⟩ : expUnit 𝔸 (t • X) ∈ T)) _ (hY s))
      have h' : exp (t • X) * exp (s • Y) = exp (s • Y) * exp (t • X) := by
        simpa only [Units.val_mul, coe_expUnit] using this
      exact h'
    have h2 : ∀ t : ℝ, Commute (exp (t • X)) Y := fun t =>
      commute_of_forall_commute_exp fun s => h1 s t
    exact commute_of_forall_commute_exp fun t => (h2 t).symm
  have hexp := isExpLieAlgebra_of_isClosed Tb hTb
  have hloc : ∀ u ∈ Tb, (u : 𝔸) ∈ hexp.nhdOne → u ∈ T := by
    intro u hu hn
    refine ⟨(expPartialHomeomorph 𝔸).symm u, hlie (hexp.symm_mem_lie (x := ⟨u, hu⟩) hn), ?_⟩
    ext
    exact hexp.exp_symm hn
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxTb : x ∈ Tb := by
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]; exact hx
  have hV : {y : 𝔸ˣ | ((x⁻¹ * y : 𝔸ˣ) : 𝔸) ∈ hexp.nhdOne} ∈ 𝓝 x := by
    have hc : Continuous fun y : 𝔸ˣ => ((x⁻¹ * y : 𝔸ˣ) : 𝔸) :=
      Units.continuous_val.comp (continuous_const.mul continuous_id)
    apply hc.continuousAt.preimage_mem_nhds
    rw [inv_mul_cancel, Units.val_one]
    exact hexp.isOpen_nhdOne.mem_nhds hexp.one_mem_nhdOne
  obtain ⟨t, htV, htT⟩ := mem_closure_iff_nhds.mp hx _ hV
  have hmem : x⁻¹ * t ∈ T :=
    hloc _ (Tb.mul_mem (Tb.inv_mem hxTb) (T.le_topologicalClosure htT)) htV
  have hx' : x = t * (x⁻¹ * t)⁻¹ := by group
  rw [hx']
  exact T.mul_mem htT (T.inv_mem hmem)

end ExpSubgroup

/-! ## Surjectivity of the exponential map -/

section Surjectivity

variable {K : Subgroup 𝔸ˣ} {B : LinearMap.BilinForm ℝ 𝔸}

omit [FiniteDimensional ℝ 𝔸] in
/-- `exp (u W u⁻¹) = u exp W u⁻¹` as units. -/
theorem expUnit_conj (u : 𝔸ˣ) (W : 𝔸) :
    expUnit 𝔸 ((u : 𝔸) * W * ↑u⁻¹) = u * expUnit 𝔸 W * u⁻¹ := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  ext
  simp only [coe_expUnit, Units.val_mul, NormedSpace.exp_units_conj]

omit [FiniteDimensional ℝ 𝔸] in
/-- The exponential of an element of the Lie algebra of `H` lies in `H`. -/
theorem expUnit_mem_of_mem_lieSubmodule {H : Subgroup 𝔸ˣ} (hH : IsClosed (H : Set 𝔸ˣ)) {X : 𝔸}
    (hX : X ∈ lieSubmodule H hH) : expUnit 𝔸 X ∈ H := by
  simpa using hX 1

/-- The image under `exp` of the Lie algebra of `H` is stable under conjugation by `H`. -/
theorem conj_mem_expUnit_image {H : Subgroup 𝔸ˣ} (hH : IsClosed (H : Set 𝔸ˣ)) {u y : 𝔸ˣ}
    (hu : u ∈ H) (hy : y ∈ expUnit 𝔸 '' (lieSubmodule H hH : Set 𝔸)) :
    u * y * u⁻¹ ∈ expUnit 𝔸 '' (lieSubmodule H hH : Set 𝔸) := by
  obtain ⟨W, hW, rfl⟩ := hy
  exact ⟨_, conj_mem_lieSubmodule hH hu hW, expUnit_conj u W⟩

/-- A neighbourhood of `1` in a closed subgroup `H` consists of exponentials of its Lie
algebra. -/
theorem exists_nhds_one_subset_expUnit_image {H : Subgroup 𝔸ˣ} (hH : IsClosed (H : Set 𝔸ˣ)) :
    ∃ V : Set 𝔸ˣ, IsOpen V ∧ (1 : 𝔸ˣ) ∈ V ∧
      ∀ u ∈ V, u ∈ H → u ∈ expUnit 𝔸 '' (lieSubmodule H hH : Set 𝔸) := by
  have h := isExpLieAlgebra_of_isClosed H hH
  refine ⟨Units.val ⁻¹' h.nhdOne, h.isOpen_nhdOne.preimage Units.continuous_val,
    by simpa using h.one_mem_nhdOne, fun u hu huH => ?_⟩
  exact ⟨_, h.symm_mem_lie (x := ⟨u, huH⟩) hu, Units.ext (h.exp_symm hu)⟩

/-- The identity component of a subgroup of `𝔸ˣ`, as a subgroup of `𝔸ˣ`. -/
def identityComponent (Z : Subgroup 𝔸ˣ) : Subgroup 𝔸ˣ :=
  (Subgroup.connectedComponentOfOne Z).map Z.subtype

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem identityComponent_le (Z : Subgroup 𝔸ˣ) : identityComponent Z ≤ Z := by
  rintro _ ⟨z, -, rfl⟩
  exact z.2

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem coe_identityComponent (Z : Subgroup 𝔸ˣ) :
    (identityComponent Z : Set 𝔸ˣ) = Subtype.val '' connectedComponent (1 : Z) := by
  rw [identityComponent, Subgroup.coe_map]
  rfl

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem isClosed_identityComponent {Z : Subgroup 𝔸ˣ} (hZ : IsClosed (Z : Set 𝔸ˣ)) :
    IsClosed (identityComponent Z : Set 𝔸ˣ) := by
  rw [coe_identityComponent]
  exact hZ.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem isConnected_identityComponent (Z : Subgroup 𝔸ˣ) :
    IsConnected (identityComponent Z : Set 𝔸ˣ) := by
  rw [coe_identityComponent]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

omit [FiniteDimensional ℝ 𝔸] in
/-- A one-parameter subgroup of `Z` lies in the identity component of `Z`. -/
theorem expUnit_smul_mem_identityComponent {Z : Subgroup 𝔸ˣ} {X : 𝔸}
    (hX : ∀ t : ℝ, expUnit 𝔸 (t • X) ∈ Z) (t : ℝ) :
    expUnit 𝔸 (t • X) ∈ identityComponent Z := by
  let c : ℝ → Z := fun s => ⟨expUnit 𝔸 (s • X), hX s⟩
  have hc : Continuous c :=
    ((continuous_expUnit 𝔸).comp (continuous_id.smul continuous_const)).subtype_mk _
  have h0 : c 0 = 1 := by
    apply Subtype.ext; ext; simp [c]
  have hmem := (isPreconnected_range hc).subset_connectedComponent (Set.mem_range_self 0)
    (Set.mem_range_self t)
  rw [h0] at hmem
  exact Subgroup.mem_map.mpr ⟨c t, hmem, rfl⟩

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] in
theorem isClosed_inf_centralizer {H : Subgroup 𝔸ˣ} (hH : IsClosed (H : Set 𝔸ˣ)) (g : 𝔸ˣ) :
    IsClosed ((H ⊓ Subgroup.centralizer {g} : Subgroup 𝔸ˣ) : Set 𝔸ˣ) := by
  have : ((Subgroup.centralizer {g} : Subgroup 𝔸ˣ) : Set 𝔸ˣ) = {k | k * g = g * k} := by
    ext k; exact Subgroup.mem_centralizer_singleton_iff
  rw [Subgroup.coe_inf, this]
  exact hH.inter (isClosed_eq (continuous_id.mul continuous_const)
    (continuous_const.mul continuous_id))

/-- In a connected closed subgroup `H`, an element commuting with the exponentials of the Lie
algebra commutes with all of `H`, since these exponentials generate `H`. -/
theorem commute_of_forall_commute_expUnit {H : Subgroup 𝔸ˣ} (hH : IsClosed (H : Set 𝔸ˣ))
    (hconn : IsConnected (H : Set 𝔸ˣ)) {g : 𝔸ˣ} (hg : g ∈ H)
    (hcomm : ∀ X ∈ lieSubmodule H hH, Commute (expUnit 𝔸 X) g) {k : 𝔸ˣ} (hk : k ∈ H) :
    Commute k g := by
  have h := isExpLieAlgebra_of_isClosed H hH
  have : ConnectedSpace H := isConnected_iff_connectedSpace.mp hconn
  have hk' : (⟨k, hk⟩ : H) ∈ Subgroup.closure (Set.range h.expG) := by
    rw [h.closure_range_expG]
    show (⟨k, hk⟩ : H) ∈ connectedComponent (1 : H)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have hle : Subgroup.closure (Set.range h.expG) ≤ Subgroup.centralizer {(⟨g, hg⟩ : H)} := by
    rw [Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    exact Subtype.ext (hcomm X X.2)
  exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp (hle hk'))

/-- For a compact subgroup `H ≤ K`, the image under `exp` of its Lie algebra is closed: by
conjugacy into a maximal commutative subspace `𝔱` it is the image of the compact set
`H × exp 𝔱` under `(u, t) ↦ u t u⁻¹`. -/
theorem isClosed_expUnit_image (hB : IsInvariantPositiveForm K B) {H : Subgroup 𝔸ˣ}
    (hHK : H ≤ K) (hHc : IsCompact (H : Set 𝔸ˣ)) :
    IsClosed (expUnit 𝔸 '' (lieSubmodule H hHc.isClosed : Set 𝔸)) := by
  set hH := hHc.isClosed
  set 𝔥 := lieSubmodule H hH
  obtain ⟨𝔱, h𝔱⟩ := exists_isMaximalCommutative 𝔥
  set T := expSubgroup 𝔱 h𝔱.commute
  have hTH : T ≤ H := by
    rintro _ ⟨X, hX, rfl⟩
    exact expUnit_mem_of_mem_lieSubmodule hH (h𝔱.le hX)
  have hTc : IsCompact (T : Set 𝔸ˣ) :=
    hHc.of_isClosed_subset (isClosed_expSubgroup hH h𝔱) hTH
  have hEeq : expUnit 𝔸 '' (𝔥 : Set 𝔸) =
      (fun p : 𝔸ˣ × 𝔸ˣ => p.1 * p.2 * p.1⁻¹) '' ((H : Set 𝔸ˣ) ×ˢ (T : Set 𝔸ˣ)) := by
    ext y
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨u, hu, hu𝔱⟩ := exists_conj_mem_of_isCompact hB hHK hHc h𝔱 hX
      refine ⟨(u⁻¹, expUnit 𝔸 (↑u * X * ↑u⁻¹)), ⟨H.inv_mem hu, _, hu𝔱, rfl⟩, ?_⟩
      simp only [expUnit_conj, inv_inv]
      group
    · rintro ⟨⟨u, t⟩, ⟨hu, Y, hY, rfl⟩, rfl⟩
      exact conj_mem_expUnit_image hH hu ⟨Y, h𝔱.le hY, rfl⟩
  rw [hEeq]
  exact ((hHc.prod hTc).image
    ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)).isClosed

/-- The exponential image is a neighbourhood of a central element `g = exp X` of a compact
subgroup `H ≤ K`. Conjugating `X` into a maximal commutative subspace `𝔱` writes `g = exp X'`
with `X' ∈ 𝔱`; near `g`, `y = g exp Z` and, conjugating `Z` into `𝔱` by `w`,
`y = w⁻¹ exp (X' + w Z w⁻¹) w`. -/
theorem exists_open_subset_expUnit_image_of_central (hB : IsInvariantPositiveForm K B)
    {H : Subgroup 𝔸ˣ} (hHK : H ≤ K) (hHc : IsCompact (H : Set 𝔸ˣ)) {X : 𝔸}
    (hX : X ∈ lieSubmodule H hHc.isClosed) (hcen : ∀ k ∈ H, Commute k (expUnit 𝔸 X)) :
    ∃ U : Set 𝔸ˣ, IsOpen U ∧ expUnit 𝔸 X ∈ U ∧
      U ∩ H ⊆ expUnit 𝔸 '' (lieSubmodule H hHc.isClosed : Set 𝔸) := by
  set hH := hHc.isClosed
  set 𝔥 := lieSubmodule H hH
  set g := expUnit 𝔸 X
  obtain ⟨𝔱, h𝔱⟩ := exists_isMaximalCommutative 𝔥
  obtain ⟨v, hv, hv𝔱⟩ := exists_conj_mem_of_isCompact hB hHK hHc h𝔱 hX
  set X' := (v : 𝔸) * X * ↑v⁻¹
  have hgX' : expUnit 𝔸 X' = g := by
    rw [expUnit_conj, (hcen v hv).eq, mul_inv_cancel_right]
  obtain ⟨V, hVo, hV1, hVE⟩ := exists_nhds_one_subset_expUnit_image hH
  refine ⟨(fun y => g⁻¹ * y) ⁻¹' V, hVo.preimage (continuous_const.mul continuous_id),
    by simpa using hV1, ?_⟩
  rintro y ⟨hyV, hyH⟩
  obtain ⟨Z, hZ, hZy⟩ :=
    hVE _ hyV (H.mul_mem (H.inv_mem (expUnit_mem_of_mem_lieSubmodule hH hX)) hyH)
  obtain ⟨w, hw, hw𝔱⟩ := exists_conj_mem_of_isCompact hB hHK hHc h𝔱 hZ
  have hwg : w * g = g * w := (hcen w hw).eq
  have hy : y = w⁻¹ * expUnit 𝔸 (X' + ↑w * Z * ↑w⁻¹) * w := by
    rw [expUnit_add_of_commute (h𝔱.commute _ hv𝔱 _ hw𝔱), hgX', expUnit_conj, hZy]
    calc y = w⁻¹ * (w * g) * (g⁻¹ * y) := by group
      _ = w⁻¹ * (g * w) * (g⁻¹ * y) := by rw [hwg]
      _ = _ := by group
  rw [hy]
  have := conj_mem_expUnit_image hH (H.inv_mem hw)
    ⟨_, 𝔥.add_mem (h𝔱.le hv𝔱) (h𝔱.le hw𝔱), rfl⟩
  simpa only [inv_inv] using this

/-- The exponential image is a neighbourhood of `g = exp X` in a closed subgroup `H ≤ K` once it
contains the identity component `Z⁰` of the centralizer of `g` in `H`. The semisimple
conjugation coordinates `(v₁, v₂) ↦ exp v₁ (g exp v₂) exp (-v₁)` cover a neighbourhood of `g`
(the fixed space of `Ad (g⁻¹)` has the complement `range (Ad (g⁻¹) - 1)`, the form being positive),
and `g exp v₂ ∈ Z⁰`. -/
theorem exists_open_subset_expUnit_image_of_identityComponent
    (hB : IsInvariantPositiveForm K B) {H : Subgroup 𝔸ˣ} (hHK : H ≤ K)
    (hH : IsClosed (H : Set 𝔸ˣ)) {X : 𝔸} (hX : X ∈ lieSubmodule H hH)
    (hZ : (identityComponent (H ⊓ Subgroup.centralizer {expUnit 𝔸 X}) : Set 𝔸ˣ) ⊆
      expUnit 𝔸 '' (lieSubmodule H hH : Set 𝔸)) :
    ∃ U : Set 𝔸ˣ, IsOpen U ∧ expUnit 𝔸 X ∈ U ∧
      U ∩ H ⊆ expUnit 𝔸 '' (lieSubmodule H hH : Set 𝔸) := by
  set 𝔥 := lieSubmodule H hH
  set g := expUnit 𝔸 X
  have h := isExpLieAlgebra_of_isClosed H hH
  have hg : g ∈ H := expUnit_mem_of_mem_lieSubmodule hH hX
  set g' : H := ⟨g, hg⟩
  set Z := H ⊓ Subgroup.centralizer {g}
  have hZ0 : ∀ W ∈ 𝔥, (∀ t : ℝ, expUnit 𝔸 (t • W) * g = g * expUnit 𝔸 (t • W)) →
      expUnit 𝔸 W ∈ identityComponent Z := by
    intro W hW hc
    have := expUnit_smul_mem_identityComponent (Z := Z) (X := W)
      (fun t => Subgroup.mem_inf.mpr ⟨hW t, Subgroup.mem_centralizer_singleton_iff.mpr (hc t)⟩) 1
    rwa [one_smul] at this
  have hgZ : g ∈ identityComponent Z := hZ0 X hX fun t => by
    rw [← expUnit_add_of_commute ((Commute.refl X).smul_left t),
      ← expUnit_add_of_commute ((Commute.refl X).smul_right t), add_comm]
  set B𝔥 : LinearMap.BilinForm ℝ 𝔥 := B.compl₁₂ 𝔥.subtype 𝔥.subtype
  have hcompl : IsCompl (LinearMap.range (h.adjointDifference g'))
      (LinearMap.ker (h.adjointDifference g')) := by
    refine Langlands.LinearAlgebra.fixedSpaceBilinearSplitting (h.adjoint g'⁻¹) B𝔥 ?_ ?_
    · intro x y
      show B ((h.adjoint g'⁻¹ x : 𝔥) : 𝔸) ((h.adjoint g'⁻¹ y : 𝔥) : 𝔸) = B (x : 𝔸) (y : 𝔸)
      rw [IsExpLieAlgebra.adjoint_val, IsExpLieAlgebra.adjoint_val]
      exact hB.conj _ (hHK (g'⁻¹).2) _ _
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      all_goals
        by_contra hne
        have hx0 : ((x : 𝔥) : 𝔸) ≠ 0 := fun h0 => hne (by
          apply Subtype.ext; apply Subtype.ext; simpa using h0)
        have h1 := hx x
        change B ((x : 𝔥) : 𝔸) ((x : 𝔥) : 𝔸) = 0 at h1
        exact (hB.pos _ hx0).ne' h1
  obtain ⟨e, he0, heq⟩ := h.semisimpleConjugationCoordinates g' hcompl
  have hgt : g' ∈ e.target := by
    have := e.map_source he0
    rwa [heq he0, IsExpLieAlgebra.conjugationSlice_zero] at this
  obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.mp e.open_target
  refine ⟨U, hUo, ?_, ?_⟩
  · have : g' ∈ Subtype.val ⁻¹' U := by rw [hU]; exact hgt
    exact this
  · rintro y ⟨hyU, hyH⟩
    have hy' : (⟨y, hyH⟩ : H) ∈ e.target := by rw [← hU]; exact hyU
    set v := e.symm ⟨y, hyH⟩
    have hv : (⟨y, hyH⟩ : H) = h.conjugationSlice g' v := by
      rw [← heq (e.map_target hy'), e.right_inv hy']
    have hv2 : ((h.expG (v.2 : 𝔥) : H) : 𝔸ˣ) ∈ identityComponent Z :=
      hZ0 _ (v.2 : 𝔥).2 fun t =>
        congrArg Subtype.val (h.commute_expG_of_mem_ker_adjointDifference g' (t • v.2)).eq
    have hm : ((g' * h.expG (v.2 : 𝔥) : H) : 𝔸ˣ) ∈ expUnit 𝔸 '' (𝔥 : Set 𝔸) :=
      hZ ((identityComponent Z).mul_mem hgZ hv2)
    have hyv : y = ((h.expG (v.1 : 𝔥) : H) : 𝔸ˣ) * ((g' * h.expG (v.2 : 𝔥) : H) : 𝔸ˣ) *
        ((h.expG (v.1 : 𝔥) : H) : 𝔸ˣ)⁻¹ := by
      have := congrArg Subtype.val hv
      rw [IsExpLieAlgebra.conjugationSlice, h.expG_neg] at this
      exact this
    rw [hyv]
    exact conj_mem_expUnit_image hH (h.expG _).2 hm

/-- **The exponential map of a compact connected linear group is onto.** Let `K` be a subgroup of
`𝔸ˣ` with an invariant positive form and `H ≤ K` a compact connected subgroup. Every element of
`H` is `exp X` for some `X` in the Lie algebra of `H`. By induction on the dimension: the image
`E` of `exp` is closed (`isClosed_expUnit_image`) and open in `H` — at a central `g` by
`exists_open_subset_expUnit_image_of_central`, and otherwise the identity component of the
centralizer of `g` has smaller dimension, so lies in `E` by induction, and
`exists_open_subset_expUnit_image_of_identityComponent` applies. -/
theorem subset_expUnit_image_of_isCompact (hB : IsInvariantPositiveForm K B) {H : Subgroup 𝔸ˣ}
    (hHK : H ≤ K) (hHc : IsCompact (H : Set 𝔸ˣ)) (hconn : IsConnected (H : Set 𝔸ˣ)) :
    (H : Set 𝔸ˣ) ⊆ expUnit 𝔸 '' (lieSubmodule H hHc.isClosed : Set 𝔸) := by
  suffices hmain : ∀ n : ℕ, ∀ H : Subgroup 𝔸ˣ, H ≤ K → ∀ hHc : IsCompact (H : Set 𝔸ˣ),
      IsConnected (H : Set 𝔸ˣ) → Module.finrank ℝ (lieSubmodule H hHc.isClosed) = n →
      (H : Set 𝔸ˣ) ⊆ expUnit 𝔸 '' (lieSubmodule H hHc.isClosed : Set 𝔸) from
    hmain _ H hHK hHc hconn rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hHK hHc hconn hn
    set hH := hHc.isClosed
    set 𝔥 := lieSubmodule H hH
    set E := expUnit 𝔸 '' (𝔥 : Set 𝔸)
    have hEo : ∀ g ∈ E, ∃ U : Set 𝔸ˣ, IsOpen U ∧ g ∈ U ∧ U ∩ H ⊆ E := by
      rintro _ ⟨X, hX, rfl⟩
      by_cases hcen : ∀ k ∈ H, Commute k (expUnit 𝔸 X)
      · exact exists_open_subset_expUnit_image_of_central hB hHK hHc hX hcen
      · refine exists_open_subset_expUnit_image_of_identityComponent hB hHK hH hX ?_
        set g := expUnit 𝔸 X
        set Z := H ⊓ Subgroup.centralizer {g}
        have hg : g ∈ H := expUnit_mem_of_mem_lieSubmodule hH hX
        have hZ₀H : identityComponent Z ≤ H := (identityComponent_le Z).trans inf_le_left
        have hZ₀c : IsCompact (identityComponent Z : Set 𝔸ˣ) :=
          hHc.of_isClosed_subset (isClosed_identityComponent (isClosed_inf_centralizer hH g))
            hZ₀H
        have hle : lieSubmodule _ hZ₀c.isClosed ≤ 𝔥 := fun W hW t => hZ₀H (hW t)
        have hlt : lieSubmodule _ hZ₀c.isClosed < 𝔥 := by
          refine lt_of_le_of_ne hle fun heq => hcen fun k hk => ?_
          refine commute_of_forall_commute_expUnit hH hconn hg (fun W hW => ?_) hk
          have hW' : W ∈ lieSubmodule _ hZ₀c.isClosed := by rw [heq]; exact hW
          have h1 := hW' 1
          rw [one_smul] at h1
          exact Subgroup.mem_centralizer_singleton_iff.mp
            (Subgroup.mem_inf.mp (identityComponent_le Z h1)).2
        have hdim := Submodule.finrank_lt_finrank_of_lt hlt
        intro z hz
        obtain ⟨W, hW, rfl⟩ := ih _ (lt_of_lt_of_eq hdim hn) _ (hZ₀H.trans hHK) hZ₀c
          (isConnected_identityComponent Z) rfl hz
        exact ⟨W, hle hW, rfl⟩
    have : ConnectedSpace H := isConnected_iff_connectedSpace.mp hconn
    have hE' : IsClopen (Subtype.val ⁻¹' E : Set H) := by
      refine ⟨(isClosed_expUnit_image hB hHK hHc).preimage continuous_subtype_val, ?_⟩
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨U, hUo, hxU, hUE⟩ := hEo _ hx
      exact ⟨Subtype.val ⁻¹' U, fun y hy => hUE ⟨hy, y.2⟩,
        hUo.preimage continuous_subtype_val, hxU⟩
    have huniv := hE'.eq_univ ⟨1, 0, 𝔥.zero_mem, by ext; simp⟩
    intro g hg
    have : (⟨g, hg⟩ : H) ∈ (Subtype.val ⁻¹' E : Set H) := by rw [huniv]; trivial
    exact this

/-- **An element commuting with a maximal commutative subspace is the exponential of one of its
elements.** Let `H ≤ K` be compact and connected, `𝔱` a maximal commutative subspace of its Lie
algebra and `t ∈ H` commuting with every element of `𝔱`. The identity component `H'` of the
centralizer of `t` in `H` contains `t` (as `t = exp Z₀` lies on the one-parameter subgroup
`exp (s Z₀)`) and the one-parameter subgroups of `𝔱`, so `𝔱` is maximal commutative in the Lie
algebra of `H'`. Writing `t = exp Z₁` in `H'` and conjugating `Z₁` into `𝔱` by `u ∈ H'`, which
commutes with `t`, gives `t = exp (u Z₁ u⁻¹)`. -/
theorem exists_mem_expUnit_eq_of_commute (hB : IsInvariantPositiveForm K B) {H : Subgroup 𝔸ˣ}
    (hHK : H ≤ K) (hHc : IsCompact (H : Set 𝔸ˣ)) (hconn : IsConnected (H : Set 𝔸ˣ))
    {𝔱 : Submodule ℝ 𝔸} (h𝔱 : IsMaximalCommutative (lieSubmodule H hHc.isClosed) 𝔱)
    {t : 𝔸ˣ} (ht : t ∈ H) (htc : ∀ X ∈ 𝔱, Commute (t : 𝔸) X) :
    ∃ Y ∈ 𝔱, expUnit 𝔸 Y = t := by
  set hH := hHc.isClosed
  set 𝔥 := lieSubmodule H hH
  set Z := H ⊓ Subgroup.centralizer {t}
  have hH'H : identityComponent Z ≤ H := (identityComponent_le Z).trans inf_le_left
  have hH'c : IsCompact (identityComponent Z : Set 𝔸ˣ) :=
    hHc.of_isClosed_subset (isClosed_identityComponent (isClosed_inf_centralizer hH t)) hH'H
  have hmem : ∀ W ∈ 𝔥, (∀ s : ℝ, Commute (t : 𝔸) (s • W)) →
      ∀ s : ℝ, expUnit 𝔸 (s • W) ∈ identityComponent Z := by
    intro W hW hc
    refine expUnit_smul_mem_identityComponent (fun s => Subgroup.mem_inf.mpr ⟨hW s, ?_⟩)
    rw [Subgroup.mem_centralizer_singleton_iff]
    ext
    simp only [Units.val_mul, coe_expUnit]
    exact (hc s).exp_right.symm.eq
  obtain ⟨Z₀, hZ₀, hZ₀t⟩ := subset_expUnit_image_of_isCompact hB hHK hHc hconn ht
  have htH' : t ∈ identityComponent Z := by
    have := hmem Z₀ hZ₀ (fun s => by
      rw [← hZ₀t, coe_expUnit]
      exact ((Commute.refl Z₀).smul_right s).exp_left) 1
    rwa [one_smul, hZ₀t] at this
  have h𝔱' : IsMaximalCommutative (lieSubmodule _ hH'c.isClosed) 𝔱 :=
    { le := fun X hX => hmem X (h𝔱.le hX) fun s => (htc X hX).smul_right s
      commute := h𝔱.commute
      maximal := fun X hX hc => h𝔱.maximal X (fun s => hH'H (hX s)) hc }
  obtain ⟨Z₁, hZ₁, hZ₁t⟩ := subset_expUnit_image_of_isCompact hB (hH'H.trans hHK) hH'c
    (isConnected_identityComponent Z) htH'
  obtain ⟨u, hu, hu𝔱⟩ := exists_conj_mem_of_isCompact hB (hH'H.trans hHK) hH'c h𝔱' hZ₁
  refine ⟨_, hu𝔱, ?_⟩
  have hut : u * t = t * u := Subgroup.mem_centralizer_singleton_iff.mp
    (Subgroup.mem_inf.mp (identityComponent_le Z hu)).2
  rw [expUnit_conj, hZ₁t, hut, mul_inv_cancel_right]

end Surjectivity

end Langlands.LinearLieGroup
