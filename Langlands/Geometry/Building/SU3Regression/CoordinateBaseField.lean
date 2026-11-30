import Langlands.Geometry.Building.SU3Regression.AffineRootsProof
import Langlands.Geometry.Building.MultipliableRootGroupCoordinatesReduction

/-!
# The quasi-split `SU_3`: the base field of rank-one coordinates

Let `G = HermitianRoot.SchemeModel.groupScheme k L H w hw` be the weighted Hermitian `SU_3` of a
separable quadratic extension `L / k`, `S` a split torus of `G` whose image is conjugate by `g`
to the diagonal cocharacter through `e : S ≅ 𝔾_m`, `Z` the centralizer of `S` (a torus) and
`C` coherent `SU_3` rank-one coordinates of the root `conjRoot e` on a quadratic tower
`C.base ⊂ C.extension` of finite separable extensions of `k`.

This module proves that `C.base = k`: the algebra map `k → C.base` is surjective
(`AlgebraicSU3RootCoordinates.algebraMap_base_surjective`), provided `k` has a unit `c` with
`c² ≠ 1`.

The argument uses the character `conjCharacter` of `Z_L` (the last diagonal entry after
conjugation by `g`).
* It is injective on `Z(k)` (`conjCharacter_eval_injective`): a diagonal isometry of the
  Hermitian form of determinant one is determined by its last entry `d₃`, since `σ(d₁) d₃ = 1`.
* For `a ∈ C.base^×` the coroot point `z_a` of `a` satisfies `z_a n z_a = n` for the Weyl point
  `n`, so its value `y_a` satisfies `σ(y_a) = y_a` or `σ(y_a) y_a = 1`
  (`conjCharacter_eval_conj_or_norm_one`).
* On the coroot points of `k^×` the character is the scalar inclusion
  (`conjCharacter_eval_corootPoint_algebraMap`), through the split torus.
* If `σ(y_a) = y_a`, then `y_a = c ∈ k^×`, so `z_a` is the coroot point of `c` by injectivity,
  and evaluating the positive root character gives `a = c`. If `σ(y_a) y_a = 1`, the same holds
  for `a c` unless `c² = 1`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.HermitianRoot.SchemeModel

open SU3Root
open Langlands.Geometry.Building

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]

local notation "σ" => conjugation k L

variable {H : DiagonalForm (fieldInvolution k L) Unit}
  {w : Unit → Lˣ} {hw : ∀ i, (w i : L) = H.weight i}
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ groupScheme k L H w hw}
  (Z : CentralizerDatum i) (g : rationalPoints (groupScheme k L H w hw))
  (e : S.toGrp ≅ (Gm (Spec (CommRingCat.of k))).toGrp)
  (he : i ≫ ((groupScheme k L H w hw).innerIso g).hom = e.hom ≫ cocharacter k L H w hw)

/-- The rational points of the centralizer inject into the rational points of `G`. -/
theorem centralizer_map_injective : Function.Injective (rationalPoints.map Z.j) := by
  have : IsClosedImmersion Z.j.hom.hom.left := Z.isClosedSubgroup
  have : Mono Z.j.hom.hom := Over.mono_of_mono_left _
  intro x y h
  exact (cancel_mono Z.j.hom.hom).mp h

/-- **The kernel of `conjCharacter` on `Z(k)` is trivial.** The matrix of `g z g⁻¹` is diagonal
with entries `d₁, d₂, d₃`; if `d₃ = 1`, then `σ(d₁) d₃ = 1` gives `d₁ = 1` and the determinant
gives `d₂ = 1`. -/
theorem eq_one_of_conjCharacter_eval_eq_one (z : rationalPoints Z.Z)
    (h : rationalCharacterEval (conjCharacter Z g e he)
      (GaloisPointComparison.rationalExtend k L Z.Z z) = 1) : z = 1 := by
  have hj := isRepresentedBy_conj Z g e he
  set P := rationalPoints.map (Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom) z with hPdef
  have hP := rationalMatrix_map_eq_diagonal hj z
  set d := fun b => rationalMatrix k L H w hw P b b with hd
  have h3 : d (Sum.inr (Sum.inr ())) = 1 := by
    change rationalMatrix k L H w hw P (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = 1
    rw [hPdef, rationalMatrix_map_last hj z, h, Units.val_one]
  have hform : PreservesForm H (Matrix.diagonal d) := by
    rw [← hP]
    exact (rationalMatrixEquiv k L H w hw P).2.1
  obtain ⟨h1, -⟩ := diagonal_preservesForm_relations (weight_ne_zero hw) hform
  rw [h3, mul_one] at h1
  have h1' : d (Sum.inl ()) = 1 := by
    have := congrArg σ h1
    rwa [conjugation_involutive k L, map_one] at this
  have hdet : Matrix.det (Matrix.diagonal d) = 1 := by
    rw [← hP]
    have h2 : Matrix.GeneralLinearGroup.det (rationalMatrixEquiv k L H w hw P).1 = 1 :=
      (rationalMatrixEquiv k L H w hw P).2.2
    have := congrArg Units.val h2
    rwa [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one] at this
  rw [Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type] at hdet
  simp only [Finset.univ_unique, Finset.prod_singleton, PUnit.default_eq_unit] at hdet
  rw [h1', h3, one_mul, mul_one] at hdet
  have hd1 : d = fun _ => 1 := by
    funext b
    rcases b with ⟨⟩ | ⟨⟩ | ⟨⟩
    · exact h1'
    · exact hdet
    · exact h3
  have hP1 : rationalMatrixEquiv k L H w hw P = 1 := by
    apply Subtype.ext
    apply Units.ext
    change rationalMatrix k L H w hw P = 1
    rw [hP, hd1, Matrix.diagonal_one]
  have hP1' : P = 1 := by
    rw [← map_one (rationalMatrixEquiv k L H w hw)] at hP1
    exact (rationalMatrixEquiv k L H w hw).injective hP1
  rw [hPdef, map_conj] at hP1'
  have hz : rationalPoints.map Z.j z = 1 := by
    have := congrArg (fun q => g⁻¹ * q * g) hP1'
    simpa [mul_assoc] using this
  apply centralizer_map_injective Z
  rw [hz, map_one]

/-- `conjCharacter` is injective on the rational points of the centralizer. -/
theorem conjCharacter_eval_injective :
    Function.Injective fun z : rationalPoints Z.Z =>
      rationalCharacterEval (conjCharacter Z g e he)
        (GaloisPointComparison.rationalExtend k L Z.Z z) := by
  intro z z' h
  have h' : rationalCharacterEval (conjCharacter Z g e he)
      (GaloisPointComparison.rationalExtend k L Z.Z (z * z'⁻¹)) = 1 := by
    simp only [map_mul, map_inv] at h ⊢
    rw [h, mul_inv_cancel]
  exact mul_inv_eq_one.mp (eq_one_of_conjCharacter_eval_eq_one Z g e he _ h')

/-- **Values at points conjugating a point into itself.** If `z n z = n` in `G(k)`, the value `y`
of `conjCharacter` at `z_L` has `σ(y) = y` or `σ(y) y = 1`. -/
theorem conjCharacter_eval_conj_or_norm_one (z : rationalPoints Z.Z)
    (n : rationalPoints (groupScheme k L H w hw))
    (h : rationalPoints.map Z.j z * n * rationalPoints.map Z.j z = n) :
    σ (rationalCharacterEval (conjCharacter Z g e he)
        (GaloisPointComparison.rationalExtend k L Z.Z z) : L) =
        (rationalCharacterEval (conjCharacter Z g e he)
          (GaloisPointComparison.rationalExtend k L Z.Z z) : L) ∨
      σ (rationalCharacterEval (conjCharacter Z g e he)
          (GaloisPointComparison.rationalExtend k L Z.Z z) : L) *
        (rationalCharacterEval (conjCharacter Z g e he)
          (GaloisPointComparison.rationalExtend k L Z.Z z) : L) = 1 := by
  have hj := isRepresentedBy_conj Z g e he
  set P := rationalPoints.map (Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom) z with hPdef
  have hP := rationalMatrix_map_eq_diagonal hj z
  have hPN : P * (g * n * g⁻¹) * P = g * n * g⁻¹ := by
    rw [hPdef, map_conj]
    calc g * rationalPoints.map Z.j z * g⁻¹ * (g * n * g⁻¹) *
          (g * rationalPoints.map Z.j z * g⁻¹) =
        g * (rationalPoints.map Z.j z * n * rationalPoints.map Z.j z) * g⁻¹ := by group
      _ = g * n * g⁻¹ := by rw [h]
  obtain ⟨a, ha⟩ := exists_mul_last_eq_one hP hPN
  have hform : PreservesForm H
      (Matrix.diagonal fun b => rationalMatrix k L H w hw P b b) := by
    rw [← hP]
    exact (rationalMatrixEquiv k L H w hw P).2.1
  have hconj := last_conj_of_mul_last_eq_one (weight_ne_zero hw) hform a ha
  have hval : (rationalCharacterEval (conjCharacter Z g e he)
      (GaloisPointComparison.rationalExtend k L Z.Z z) : L) =
        rationalMatrix k L H w hw P (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) :=
    (rationalMatrix_map_last hj z).symm
  rw [hval]
  exact hconj

/-- On the image of the split torus, `conjCharacter` is the scalar extension of the
character `conjRoot e` of `S`. -/
theorem conjCharacter_eval_extend_map (s : rationalPoints S.toGrp) :
    rationalCharacterEval (conjCharacter Z g e he)
        (GaloisPointComparison.rationalExtend k L Z.Z (rationalPoints.map Z.s s)) =
      Units.map (algebraMap k L).toMonoidHom
        (rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm (conjRoot e))
          s) := by
  rw [GaloisPointComparison.rationalExtend_map, ← rationalCharacterEval_characterRestrict,
    characterRestrict_conjCharacter, GaloisPointComparison.rationalCharacterEval_extend]

end Langlands.GroupScheme.HermitianRoot.SchemeModel

namespace Langlands.Geometry.Building.AlgebraicSU3RootCoordinates

open Langlands.GroupScheme.HermitianRoot.SchemeModel SU3Root

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  {H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution k L) Unit}
  {w : Unit → Lˣ} {hw : ∀ i, (w i : L) = H.weight i}
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ HermitianRoot.SchemeModel.groupScheme k L H w hw}
  (Z : CentralizerDatum i) (g : rationalPoints (HermitianRoot.SchemeModel.groupScheme k L H w hw))
  (e : S.toGrp ≅ (Gm (Spec (CommRingCat.of k))).toGrp)
  (he : i ≫ ((HermitianRoot.SchemeModel.groupScheme k L H w hw).innerIso g).hom =
    e.hom ≫ HermitianRoot.SchemeModel.cocharacter k L H w hw)
  (hZ : IsTorus Z.Z)
  (C : AlgebraicSU3RootCoordinates (Z := Z.asTorus hZ) i Z.j Z.s (conjRoot e))

local notation "σ" => SU3Root.conjugation k L

/-- A unit of the coordinate field fixed by the quadratic conjugation is its own diagonal root
scalar. -/
theorem diagonalRootScalar_of_bar_eq (t : C.extensionˣ)
    (ht : (SU3Root.fieldInvolution C.base C.extension).bar (t : C.extension) = t) :
    SU3Root.diagonalRootScalar (SU3Root.fieldInvolution C.base C.extension) t = t := by
  apply Units.ext
  simp only [SU3Root.diagonalRootScalar, Units.val_mul, SU3Root.barUnit_val,
    Units.val_inv_eq_inv_val, ht]
  rw [mul_assoc, mul_inv_cancel₀ t.ne_zero, mul_one]

/-- The scalar inclusion of a unit of the base field is fixed by the quadratic conjugation. -/
theorem bar_algebraMap (c : k) :
    (SU3Root.fieldInvolution C.base C.extension).bar (algebraMap k C.extension c) =
      algebraMap k C.extension c := by
  rw [SU3Root.fieldInvolution_bar, IsScalarTower.algebraMap_apply k C.base C.extension,
    AlgEquiv.commutes]

/-- **`conjCharacter` on coroot points of base-field units.** The value of `conjCharacter` at the
coroot point of `c ∈ k^×` is `c`. -/
theorem conjCharacter_eval_corootPoint_algebraMap (hi : IsMaximalSplitTorus i) (c : kˣ) :
    rationalCharacterEval (conjCharacter Z g e he)
        (GaloisPointComparison.rationalExtend k L Z.Z
          (C.corootPoint (Units.map (algebraMap k C.extension).toMonoidHom c))) =
      Units.map (algebraMap k L).toMonoidHom c := by
  have : IsClosedImmersion Z.j.hom.hom.left := Z.isClosedSubgroup
  have : Mono Z.j.hom.hom := Over.mono_of_mono_left _
  obtain ⟨s, hs⟩ := C.exists_map_eq_corootPoint hi Z.comp_eq c
  have hval := C.rationalCharacterEval_extend_map s
  rw [hs, C.character_corootPoint, diagonalRootScalar_of_bar_eq Z e hZ C _
    (by simpa using bar_algebraMap Z e hZ C (c : k))] at hval
  have hbs : rationalCharacterEval ((rationalCharacters.equivCharacterLattice S).symm
      (conjRoot e)) s = c :=
    (Units.map_injective (algebraMap k C.extension).injective hval).symm
  rw [← hs]
  exact (conjCharacter_eval_extend_map Z g e he s).trans (by rw [hbs])

/-- The Weyl point commutes past the coroot point of an element of the base: `z n z = n`. -/
theorem corootPoint_mul_weyl_mul_corootPoint (t : C.extensionˣ)
    (ht : (SU3Root.fieldInvolution C.base C.extension).bar (t : C.extension) = t) :
    rationalPoints.map Z.j (C.corootPoint t) *
        C.rho (RankOneCoordinateMatrices.su3WeylPoint
          (SU3Root.fieldInvolution C.base C.extension)) *
        rationalPoints.map Z.j (C.corootPoint t) =
      C.rho (RankOneCoordinateMatrices.su3WeylPoint
        (SU3Root.fieldInvolution C.base C.extension)) := by
  have hW : (⟨SU3Root.diagonal (SU3Root.fieldInvolution C.base C.extension) t,
        SU3Root.diagonal_mem_specialUnitarySubgroup
          (SU3Root.fieldInvolution C.base C.extension) t⟩ :
        SU3Root.specialUnitarySubgroup (SU3Root.fieldInvolution C.base C.extension)) *
      RankOneCoordinateMatrices.su3WeylPoint (SU3Root.fieldInvolution C.base C.extension) *
      ⟨SU3Root.diagonal (SU3Root.fieldInvolution C.base C.extension) t,
        SU3Root.diagonal_mem_specialUnitarySubgroup
          (SU3Root.fieldInvolution C.base C.extension) t⟩ =
      RankOneCoordinateMatrices.su3WeylPoint (SU3Root.fieldInvolution C.base C.extension) :=
    Subtype.ext (SU3Root.diagonal_mul_weylElement_mul_diagonal _ t ht)
  have hm := C.map_corootPoint t
  rw [hm, ← map_mul, ← map_mul, hW]

/-- If the value of `conjCharacter` at the coroot point of `a ∈ C.base^×` is fixed by the
conjugation of `L / k`, then `a` lies in the image of `k`. -/
theorem mem_range_of_conjCharacter_eval_fixed (hi : IsMaximalSplitTorus i) (a : C.base)
    (ha : a ≠ 0)
    (hfix : σ (rationalCharacterEval (conjCharacter Z g e he)
        (GaloisPointComparison.rationalExtend k L Z.Z
          (C.corootPoint (Units.mk0 (algebraMap C.base C.extension a)
            ((map_ne_zero_iff _ (algebraMap C.base C.extension).injective).mpr ha)))) : L) =
      (rationalCharacterEval (conjCharacter Z g e he)
        (GaloisPointComparison.rationalExtend k L Z.Z
          (C.corootPoint (Units.mk0 (algebraMap C.base C.extension a)
            ((map_ne_zero_iff _ (algebraMap C.base C.extension).injective).mpr ha)))) : L)) :
    ∃ c : k, algebraMap k C.base c = a := by
  set t : C.extensionˣ := Units.mk0 (algebraMap C.base C.extension a)
    ((map_ne_zero_iff _ (algebraMap C.base C.extension).injective).mpr ha) with htdef
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_conjugation_eq k L hfix
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact (Units.ne_zero _) hc.symm
  set u : kˣ := Units.mk0 c hc0 with hudef
  have hu := C.conjCharacter_eval_corootPoint_algebraMap Z g e he hZ hi u
  have heq : C.corootPoint t = C.corootPoint (Units.map (algebraMap k C.extension).toMonoidHom u) :=
    conjCharacter_eval_injective Z g e he (Units.ext (by
      beta_reduce
      rw [hu, ← hc]
      rfl))
  have hχ := congrArg (fun z => rationalCharacterEval C.positive.character
    (GaloisPointComparison.rationalExtend k C.extension Z.Z z)) heq
  simp only at hχ
  rw [C.character_corootPoint, C.character_corootPoint,
    diagonalRootScalar_of_bar_eq Z e hZ C t (by
      rw [htdef, Units.val_mk0, SU3Root.fieldInvolution_bar, AlgEquiv.commutes]),
    diagonalRootScalar_of_bar_eq Z e hZ C _ (by simpa using bar_algebraMap Z e hZ C (u : k))] at hχ
  refine ⟨c, (algebraMap C.base C.extension).injective ?_⟩
  have := congrArg Units.val hχ
  rw [htdef, Units.val_mk0] at this
  rw [← IsScalarTower.algebraMap_apply, this]
  rfl

include g he in
/-- **The base of the coordinate tower is `k`.** For coherent `SU_3` rank-one coordinates of the
root `conjRoot e`, the algebra map `k → C.base` is surjective, provided `k` has a unit `c` with
`c² ≠ 1`. -/
theorem algebraMap_base_surjective (hi : IsMaximalSplitTorus i) (c : kˣ)
    (hc : (c : k) ^ 2 ≠ 1) : Function.Surjective (algebraMap k C.base) := by
  intro a
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero]⟩
  -- The value at the coroot point of a nonzero element of the base.
  let y : ∀ b : C.base, b ≠ 0 → Lˣ := fun b hb => rationalCharacterEval (conjCharacter Z g e he)
    (GaloisPointComparison.rationalExtend k L Z.Z
      (C.corootPoint (Units.mk0 (algebraMap C.base C.extension b)
        ((map_ne_zero_iff _ (algebraMap C.base C.extension).injective).mpr hb))))
  have hdich : ∀ b (hb : b ≠ 0), σ (y b hb : L) = y b hb ∨ σ (y b hb : L) * y b hb = 1 := by
    intro b hb
    apply conjCharacter_eval_conj_or_norm_one Z g e he _ _
    apply corootPoint_mul_weyl_mul_corootPoint Z e hZ C
    rw [Units.val_mk0, SU3Root.fieldInvolution_bar, AlgEquiv.commutes]
  rcases hdich a ha with hfix | hnorm
  · exact C.mem_range_of_conjCharacter_eval_fixed Z g e he hZ hi a ha hfix
  -- Otherwise the product with `c` has a fixed value.
  have hc0 : algebraMap k C.base (c : k) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k C.base).injective).mpr c.ne_zero
  have hac : a * algebraMap k C.base (c : k) ≠ 0 := mul_ne_zero ha hc0
  have hy : (y (a * algebraMap k C.base (c : k)) hac : L) = y a ha * algebraMap k L c := by
    have ht : Units.mk0 (algebraMap C.base C.extension (a * algebraMap k C.base (c : k)))
          ((map_ne_zero_iff _ (algebraMap C.base C.extension).injective).mpr hac) =
        Units.mk0 (algebraMap C.base C.extension a)
          ((map_ne_zero_iff _ (algebraMap C.base C.extension).injective).mpr ha) *
        Units.map (algebraMap k C.extension).toMonoidHom c := by
      apply Units.ext
      simp [IsScalarTower.algebraMap_apply k C.base C.extension]
    simp only [y]
    rw [ht, map_mul, map_mul, map_mul,
      C.conjCharacter_eval_corootPoint_algebraMap Z g e he hZ hi c]
    rfl
  rcases hdich _ hac with hfix' | hnorm'
  · obtain ⟨d, hd⟩ := C.mem_range_of_conjCharacter_eval_fixed Z g e he hZ hi _ hac hfix'
    refine ⟨d / c, ?_⟩
    rw [map_div₀, hd, mul_div_assoc, div_self hc0, mul_one]
  · exfalso
    apply hc
    rw [hy, map_mul, AlgEquiv.commutes] at hnorm'
    have h2 : algebraMap k L ((c : k) ^ 2) = algebraMap k L 1 := by
      rw [map_one, map_pow, ← hnorm',
        show σ (y a ha : L) * algebraMap k L c * ((y a ha : L) * algebraMap k L c) =
          (σ (y a ha : L) * (y a ha : L)) * algebraMap k L c ^ 2 by ring, hnorm, one_mul]
    exact (algebraMap k L).injective h2

end Langlands.Geometry.Building.AlgebraicSU3RootCoordinates
