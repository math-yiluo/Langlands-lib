import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.Shimura.Unitary.DivisionSimilitudeSplitCentre
import Langlands.Shimura.Unitary.DivisionCondition
import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Global.PositiveRealTorusIntrinsic
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.GroupScheme.Rational.KernelCentralizerLie
import Langlands.GroupScheme.Torus.Lattice
import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.GroupScheme.MultiplicativePointTopology
import Langlands.Automorphic.GroupSchemeInvariantForms

/-! # Positive real scalars in the split centre of the Harris similitude group

For a division datum `D`, the canonical split-centre subgroup `A_G` of the adelic points of
the similitude group scheme `GG = D.rationalGroupScheme` contains the positive real scalars of
`GG(ℝ)`, placed at infinity with trivial finite component
(`adelicPointsContinuousEquiv_symm_realScalar_mem_canonicalSubgroup`). Consequently a function on
`GG(𝔸)` that is left invariant under `A_G GG(ℚ)` is right invariant under these scalars.
See `SimilitudeScalarSplitCentre.md`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite NumberField
open scoped CategoryTheory.MonObj NNReal TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

section PointsMap

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] (σ : AlgebraInvolution R A)

/-- Coefficient change carries scalar similitudes to scalar similitudes. -/
theorem pointsMap_scalarSimilitude {S T : Type} [CommRing S] [Algebra R S] [CommRing T]
    [Algebra R T] (f : S →ₐ[R] T) (z : Sˣ) :
    σ.pointsMap f ((σ.baseChange S).scalarSimilitude z) =
      (σ.baseChange T).scalarSimilitude (Units.map f.toRingHom.toMonoidHom z) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact changeCoefficients_scalar f z.val
  · exact _root_.map_pow (Units.map f.toRingHom.toMonoidHom) z 2

end PointsMap

namespace SchemeModel

open Langlands.GroupScheme

variable {k A : Type} [Field k] [Ring A] [Algebra k A] (σ : AlgebraInvolution k A)
  {κ : Type} [Fintype κ] (b : Module.Basis κ k A)

/-- Coefficient change along a morphism of coefficient algebras carries scalar similitudes to
scalar similitudes. -/
private theorem baseChangeMap_scalarSimilitude {B B' : CommAlgCat (CommRingCat.of k)}
    (f : B ⟶ B') (z : Bˣ) :
    σ.baseChangeMap f ((σ.baseChange B).scalarSimilitude z) =
      (σ.baseChange B').scalarSimilitude (Units.map f.hom.toRingHom.toMonoidHom z) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact changeCoefficients_scalar f.hom z.val
  · exact _root_.map_pow (Units.map f.hom.toRingHom.toMonoidHom) z 2

/-- On affine points, the scalar torus sends a unit `z` to the scalar similitude `z`. -/
theorem affinePointsEquiv_scalarTorus (B : CommAlgCat (CommRingCat.of k))
    (y : GroupScheme.affinePoints (Gm (Spec (CommRingCat.of k))).toGrp B) :
    affinePointsEquiv b σ B (y ≫ (scalarTorus b σ).hom.hom) =
      (σ.baseChange B).scalarSimilitude (Gm.affineUnitsEquiv (CommRingCat.of k) B y) := by
  let T := (algSpec (CommRingCat.of k)).obj (op B)
  let i := Corepresented.affineSectionsIso (R := CommRingCat.of k) B
  have h := @Corepresented.map_affineSectionsIso_pointsEquiv (CommRingCat.of k)
    (AlgebraInvolution.similitudeFunctor.{0, 0, 0} σ) (σ.similitudeCoordinateAlgebra b)
    (σ.similitudeCorepresentableBy b) B (y ≫ (scalarTorus b σ).hom.hom)
  change σ.baseChangeMap i.hom (pointsEquiv b σ T (y ≫ (scalarTorus b σ).hom.hom)) =
    affinePointsEquiv b σ B (y ≫ (scalarTorus b σ).hom.hom) at h
  rw [← h, scalarTorus_points, GeneralLinear.gm_pointsEquiv_eq_affinePointsEquiv,
    baseChangeMap_scalarSimilitude]
  congr 1
  apply Units.ext
  exact ConcreteCategory.congr_hom i.inv_hom_id _

end SchemeModel

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open IsDedekindDomain

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- The identity character of `𝔾_m` evaluates a point to its unit. -/
private theorem characterValue_id_gm
    (x : AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp) :
    Lie.characterValue (𝟙 (Gm (Spec (CommRingCat.of ℚ)))) x =
      Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) x := by
  change Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ))
    (x ≫ (CommGroupScheme.groupHom (𝟙 (Gm (Spec (CommRingCat.of ℚ))))).hom.hom) = _
  change Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) (x ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- A point of `𝔾_m(𝔸)` whose unit is a positive scalar idele lies in the positive real
subgroup. -/
private theorem mem_intrinsicSubgroup_gm
    (x : AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp)
    (hx : Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) x ∈
      PositiveRealTorus.scalarSubgroup ℚ) :
    x ∈ PositiveRealTorus.intrinsicSubgroup ℚ (Gm (Spec (CommRingCat.of ℚ))) := by
  rw [PositiveRealTorus.mem_intrinsicSubgroup_iff]
  obtain ⟨a, ha⟩ := hx
  intro χ
  rw [eq_gmEndEquiv_zsmul ℚ χ, Lie.characterValue_zsmul, characterValue_id_gm, ← ha]
  exact ⟨a ^ gmEndEquiv ℚ χ, map_zpow (PositiveRealIdeles.full ℚ) _ _⟩

/-- The positive real idele `t` has infinite component `t` and finite component `1`. -/
private theorem positiveIdele_components (t : ℝ≥0ˣ) :
    AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
        (PositiveRealIdeles.full ℚ t).val =
      RationalRealAdelicPoints.infiniteRealAlgebraMap ((t : ℝ≥0) : ℝ) ∧
    AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
        (PositiveRealIdeles.full ℚ t).val = 1 := by
  refine ⟨?_, ?_⟩
  · funext v
    have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
    subst v
    rw [RationalRealAdelicPoints.infiniteRealAlgebraMap_apply_infinitePlace]
    change PositiveRealIdeles.realEmbedding ℚ Rat.infinitePlace ((t : ℝ≥0) : ℝ) = _
    rw [PositiveRealIdeles.realEmbedding, dite_eq_left Rat.isReal_infinitePlace]
    rfl
  · rfl

/-- The real scalar similitude `t` of `GG(ℝ)`, for a nonzero real number `t`; its multiplier
is `t²`. -/
def realScalar (t : ℝ) (ht : t ≠ 0) : D.rationalInvolution.Points ℝ :=
  (D.rationalInvolution.baseChange ℝ).scalarSimilitude (Units.mk0 t ht)

variable (hD : D.IsDivision)

include hD in
/-- **Positive real scalars lie in the split centre.** For a division datum, the point of
`GG(𝔸)` with archimedean component the scalar `t > 0` of `GG(ℝ)` and finite component `1` lies
in the canonical split-centre subgroup `A_G`. -/
theorem adelicPointsContinuousEquiv_symm_realScalar_mem_canonicalSubgroup (t : ℝ)
    (ht : 0 < t) :
    D.adelicPointsContinuousEquiv.symm (D.realScalar t ht.ne', 1) ∈
      canonicalSubgroup ℚ D.rationalGroupScheme := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  let S := SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
  have hS : IsSplitComponent S :=
    SchemeModel.scalarTorus_isSplitComponent D.rationalBasis D.rationalInvolution hD
  rw [← imageSubgroup_eq_canonicalSubgroup hS]
  let t' : ℝ≥0ˣ := Units.mk0 ⟨t, ht.le⟩ (by
    intro h
    exact ht.ne' (congrArg Subtype.val h))
  let a : Ideles ℚ := PositiveRealIdeles.full ℚ t'
  let y := (Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ))).symm a
  have hy : Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) y = a :=
    MulEquiv.apply_symm_apply _ a
  refine ⟨y, mem_intrinsicSubgroup_gm y (by rw [hy]; exact ⟨t', rfl⟩), ?_⟩
  apply D.adelicPointsContinuousEquiv.injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  change D.adelicPointsContinuousEquiv (y ≫ S.hom.hom) = _
  have hA : SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
      (CommAlgCat.of ℚ (Adeles ℚ)) (y ≫ S.hom.hom) =
      (D.rationalInvolution.baseChange (Adeles ℚ)).scalarSimilitude a := by
    rw [SchemeModel.affinePointsEquiv_scalarTorus, hy]
  have hmap {T : CommAlgCat ℚ} (f : CommAlgCat.of ℚ (Adeles ℚ) ⟶ T) :
      SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution T
          (D.rationalGroupScheme.affinePointMap f (y ≫ S.hom.hom)) =
        D.rationalInvolution.pointsMap f.hom
          (SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution _ (y ≫ S.hom.hom)) :=
    SchemeModel.affinePointsEquiv_naturality D.rationalBasis D.rationalInvolution f (y ≫ S.hom.hom)
  obtain ⟨hinf, hfin⟩ := positiveIdele_components t'
  have hI : AdelicGroupPoints.infinite ℚ D.rationalGroupScheme (y ≫ S.hom.hom) =
      (D.rationalGroupScheme).affinePointMap
        (CommAlgCat.ofHom (X := Adeles ℚ)
          (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)))
        (y ≫ S.hom.hom) := rfl
  have hF : AdelicGroupPoints.finite ℚ D.rationalGroupScheme (y ≫ S.hom.hom) =
      (D.rationalGroupScheme).affinePointMap
        (CommAlgCat.ofHom (X := Adeles ℚ)
          (AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)))
        (y ≫ S.hom.hom) := rfl
  rw [adelicPointsContinuousEquiv_apply, hI, hF]
  apply Prod.ext
  · have := D.finite_rat
    change D.rationalInvolution.pointsMap
        RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm.toAlgEquiv.toAlgHom
        (SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
          (CommAlgCat.of ℚ (InfiniteAdeles ℚ)) _) = _
    rw [hmap, hA, pointsMap_scalarSimilitude,
      pointsMap_scalarSimilitude]
    change _ = (D.rationalInvolution.baseChange ℝ).scalarSimilitude (Units.mk0 t ht.ne')
    congr 1
    apply Units.ext
    change RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm
      (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ) a.val) = t
    rw [hinf]
    exact RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm_apply_apply t
  · change SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
        (CommAlgCat.of ℚ (FiniteAdeles ℚ)) _ = 1
    rw [hmap, hA, pointsMap_scalarSimilitude]
    have h1 : Units.map (AlgHom.snd ℚ (InfiniteAdeleRing ℚ)
        (FiniteAdeleRing (𝓞 ℚ) ℚ)).toRingHom.toMonoidHom a = 1 :=
      Units.ext hfin
    exact (congrArg (D.rationalInvolution.baseChange (FiniteAdeles ℚ)).scalarSimilitude h1).trans
      (_root_.map_one _)

include hD in
/-- **Right invariance under positive scalars.** A function on `GG(ℝ) × GG(𝔸_f)` whose
pullback to `GG(𝔸)` is left invariant under `A_G G(ℚ)` is right invariant under the positive
real scalars of `GG(ℝ)`. -/
theorem apply_mul_realScalar_eq_of_isLeftInvariantUnder {f : D.AdelicPoints → ℂ}
    (hf : Automorphic.GroupSchemeFunctions.IsLeftInvariantUnder ℚ D.rationalGroupScheme
      (canonicalRationalSubgroup ℚ D.rationalGroupScheme) (f ∘ D.adelicPointsContinuousEquiv))
    (t : ℝ) (ht : 0 < t) (p : D.AdelicPoints) :
    f (p.1 * D.realScalar t ht.ne', p.2) = f p := by
  let z : D.AdelicPoints := (D.realScalar t ht.ne', 1)
  have hz := D.adelicPointsContinuousEquiv_symm_realScalar_mem_canonicalSubgroup hD t ht
  have hmem : D.adelicPointsContinuousEquiv.symm z ∈
      canonicalRationalSubgroup ℚ D.rationalGroupScheme :=
    Subgroup.mem_sup_left hz
  have h := hf _ hmem (D.adelicPointsContinuousEquiv.symm p)
  simp only [Function.comp_apply, _root_.map_mul, ContinuousMulEquiv.apply_symm_apply] at h
  rw [← h]
  congr 1
  apply Prod.ext
  · exact ((D.rationalInvolution.baseChange ℝ).scalarSimilitude_commute
      (Units.mk0 t ht.ne') p.1).eq.symm
  · exact (one_mul p.2).symm

end Langlands.Shimura.CentralSimpleUnitaryData
