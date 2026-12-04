import Langlands.Shimura.Unitary.SimilitudeAffinePointTopology
import Langlands.Shimura.Unitary.SimilitudeAdelicSmoothFunctions
import Langlands.Shimura.Unitary.PointsSplit
import Langlands.Global.RealSplitTorusAdelicComparison
import Langlands.Global.AdelicWeilRestrictionArchimedean

/-! # The adelic points of the Harris similitude group scheme

For the Harris similitude group `GG` of `D.rationalInvolution`, the adelic points
`AdelicGroupPoints ℚ D.rationalGroupScheme` of its rational group scheme, with the topology
induced by regular functions, form the topological group `D.AdelicPoints = GG(ℝ) × GG(𝔸_f)`
(`adelicPointsContinuousEquiv`). The isomorphism identifies the infinite and finite factors
of the adelic points with `GG(ℝ)` and `GG(𝔸_f)`, and the rational points with the diagonal
image of `GG(ℚ)` (`map_rationalSubgroup_adelicPointsContinuousEquiv`).
See `SimilitudeAdelicGroupPoints.md`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite NumberField IsDedekindDomain Algebra
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Global.RationalRealAdelicPoints

theorem infiniteRealAlgebraMap_apply_infinitePlace (x : ℝ) :
    infiniteRealAlgebraMap x Rat.infinitePlace = AdelicWeilRestriction.realRatCompletion x := by
  change PositiveRealIdeles.realEmbedding ℚ Rat.infinitePlace x = _
  rw [PositiveRealIdeles.realEmbedding, dite_eq_left Rat.isReal_infinitePlace]
  rfl

theorem infiniteRealAlgebraMap_bijective : Function.Bijective infiniteRealAlgebraMap := by
  let e := AdelicWeilRestriction.realRatCompletion
  constructor
  · intro a b hab
    apply e.injective
    rw [← infiniteRealAlgebraMap_apply_infinitePlace,
      ← infiniteRealAlgebraMap_apply_infinitePlace, hab]
  · intro y
    refine ⟨e.symm (y Rat.infinitePlace), ?_⟩
    funext v
    have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
    subst v
    rw [infiniteRealAlgebraMap_apply_infinitePlace, AlgEquiv.apply_symm_apply]

/-- **The real numbers are the rational infinite adeles**: the real embedding at the unique
infinite place of `ℚ`, as an isomorphism of topological `ℚ`-algebras. -/
def infiniteRealContinuousAlgEquiv : ℝ ≃A[ℚ] InfiniteAdeles ℚ where
  toAlgEquiv := AlgEquiv.ofBijective infiniteRealAlgebraMap infiniteRealAlgebraMap_bijective
  continuous_toFun := PositiveRealIdeles.continuous_infiniteRealEmbedding ℚ
  continuous_invFun := by
    have h : (AlgEquiv.ofBijective infiniteRealAlgebraMap
        infiniteRealAlgebraMap_bijective).symm =
        fun y : InfiniteAdeles ℚ => AdelicWeilRestriction.realRatCompletion.symm
          (y Rat.infinitePlace) := by
      funext y
      apply (AlgEquiv.ofBijective infiniteRealAlgebraMap infiniteRealAlgebraMap_bijective).injective
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.ofBijective_apply]
      funext v
      have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
      subst v
      rw [infiniteRealAlgebraMap_apply_infinitePlace, AlgEquiv.apply_symm_apply]
    change Continuous (AlgEquiv.ofBijective infiniteRealAlgebraMap
      infiniteRealAlgebraMap_bijective).symm
    rw [h]
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      Rat.isReal_infinitePlace).continuous.comp (continuous_apply Rat.infinitePlace)

@[simp] theorem infiniteRealContinuousAlgEquiv_apply (x : ℝ) :
    infiniteRealContinuousAlgEquiv x = infiniteRealAlgebraMap x := rfl

end Langlands.Global.RationalRealAdelicPoints

namespace Langlands.Shimura.AlgebraInvolution

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] (σ : AlgebraInvolution R A)

/-- The base change of the involution to `R` itself, transported along `R ⊗_R A ≅ A`. -/
private theorem lid_baseChange (x : R ⊗[R] A) :
    (Algebra.TensorProduct.lid R A).toRingHom (σ.baseChange R x) =
      σ ((Algebra.TensorProduct.lid R A).toRingHom x) := by
  change Algebra.TensorProduct.lid R A (σ.baseChange R x) =
    σ (Algebra.TensorProduct.lid R A x)
  induction x using TensorProduct.inductionOn with
  | tmul r a => simp [baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem lid_algebraMap (r : R) :
    (Algebra.TensorProduct.lid R A).toRingHom (algebraMap R (R ⊗[R] A) r) =
      algebraMap R A (RingHom.id R r) := by
  change Algebra.TensorProduct.lid R A (algebraMap R (R ⊗[R] A) r) = algebraMap R A r
  exact (Algebra.TensorProduct.lid R A).commutes r

/-- **Base points**: the similitudes of `A` are the points of the similitude group over the
base ring `R`, through the diagonal map `a ↦ 1 ⊗ a`. -/
def basePointsEquiv : σ.similitudes ≃* σ.Points R where
  toFun := σ.diagonalPoints R
  invFun := (σ.baseChange R).map σ (Algebra.TensorProduct.lid R A).toRingHom (RingHom.id R)
    (lid_baseChange σ) (lid_algebraMap (A := A))
  left_inv g := by
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change Algebra.TensorProduct.lid R A ((1 : R) ⊗ₜ[R] (g.1.1 : A)) = g.1.1
      rw [Algebra.TensorProduct.lid_tmul, one_smul]
    · rfl
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change (1 : R) ⊗ₜ[R] Algebra.TensorProduct.lid R A (y.1.1 : R ⊗[R] A) = y.1.1
      rw [← Algebra.TensorProduct.lid_symm_apply, AlgEquiv.symm_apply_apply]
    · rfl
  map_mul' := _root_.map_mul _

@[simp] theorem basePointsEquiv_apply (g : σ.similitudes) :
    σ.basePointsEquiv g = σ.diagonalPoints R g := rfl

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- The rational points of the rational group scheme are the rational similitudes. -/
def rationalPointsEquiv :
    RationalGroupPoints ℚ D.rationalGroupScheme ≃* D.rationalInvolution.similitudes :=
  (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ)).trans
    (D.rationalInvolution.basePointsEquiv).symm

theorem rationalAffinePointsEquiv_rational (x : RationalGroupPoints ℚ D.rationalGroupScheme) :
    D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ) x =
      D.rationalInvolution.diagonalPoints ℚ (D.rationalPointsEquiv x) :=
  ((D.rationalInvolution.basePointsEquiv).apply_symm_apply
    (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ) x)).symm

/-- **Real points**: the points over the rational infinite adeles are the real points
`GG(ℝ)`. -/
def infiniteAdelicPointsContinuousEquiv :
    InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme ≃ₜ* D.rationalInvolution.Points ℝ :=
  haveI := D.finite_rat
  (SchemeModel.affinePointsContinuousEquiv D.rationalBasis D.rationalInvolution
    (InfiniteAdeles ℚ)).trans
    (D.rationalInvolution.pointsContinuousEquiv
      RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm)

/-- **Finite adelic points**: the points over the rational finite adeles are `GG(𝔸_f)`. -/
def finiteAdelicPointsContinuousEquiv :
    FiniteAdelicGroupPoints ℚ D.rationalGroupScheme ≃ₜ*
      D.rationalInvolution.FiniteAdelicPoints :=
  SchemeModel.affinePointsContinuousEquiv D.rationalBasis D.rationalInvolution (FiniteAdeles ℚ)

/-- **The adelic points of the similitude group scheme** are `GG(ℝ) × GG(𝔸_f)`, as
topological groups: the infinite factor goes to `GG(ℝ)` and the finite factor to `GG(𝔸_f)`. -/
def adelicPointsContinuousEquiv :
    AdelicGroupPoints ℚ D.rationalGroupScheme ≃ₜ* D.AdelicPoints :=
  (AdelicGroupPoints.split ℚ D.rationalGroupScheme).trans
    { toMulEquiv := MulEquiv.prodCongr D.infiniteAdelicPointsContinuousEquiv.toMulEquiv
        D.finiteAdelicPointsContinuousEquiv.toMulEquiv
      continuous_toFun := D.infiniteAdelicPointsContinuousEquiv.continuous.prodMap
        D.finiteAdelicPointsContinuousEquiv.continuous
      continuous_invFun := D.infiniteAdelicPointsContinuousEquiv.symm.continuous.prodMap
        D.finiteAdelicPointsContinuousEquiv.symm.continuous }

theorem adelicPointsContinuousEquiv_apply (g : AdelicGroupPoints ℚ D.rationalGroupScheme) :
    D.adelicPointsContinuousEquiv g =
      (D.infiniteAdelicPointsContinuousEquiv (AdelicGroupPoints.infinite ℚ _ g),
        D.finiteAdelicPointsContinuousEquiv (AdelicGroupPoints.finite ℚ _ g)) :=
  rfl

theorem adelicPointsContinuousEquiv_pair
    (a : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)
    (b : FiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
    D.adelicPointsContinuousEquiv (AdelicGroupPoints.pair ℚ _ a b) =
      (D.infiniteAdelicPointsContinuousEquiv a, D.finiteAdelicPointsContinuousEquiv b) := by
  rw [adelicPointsContinuousEquiv_apply, AdelicGroupPoints.infinite_pair,
    AdelicGroupPoints.finite_pair]

theorem adelicPointsContinuousEquiv_ofInfinite
    (a : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
    D.adelicPointsContinuousEquiv (AdelicGroupPoints.ofInfinite ℚ _ a) =
      (D.infiniteAdelicPointsContinuousEquiv a, 1) := by
  rw [AdelicGroupPoints.ofInfinite_eq_pair, adelicPointsContinuousEquiv_pair, _root_.map_one]

theorem adelicPointsContinuousEquiv_ofFinite
    (b : FiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
    D.adelicPointsContinuousEquiv (AdelicGroupPoints.ofFinite ℚ _ b) =
      (1, D.finiteAdelicPointsContinuousEquiv b) := by
  rw [AdelicGroupPoints.ofFinite_eq_pair, adelicPointsContinuousEquiv_pair, _root_.map_one]

/-- A rational point, extended to any coefficient algebra, is the diagonal point of the
corresponding rational similitude. -/
theorem affinePointsEquiv_affinePointMap_rational {T : CommAlgCat ℚ}
    (f : CommAlgCat.of ℚ ℚ ⟶ T) (x : RationalGroupPoints ℚ D.rationalGroupScheme) :
    SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution T
        ((D.rationalGroupScheme).affinePointMap f x) =
      D.rationalInvolution.diagonalPoints T (D.rationalPointsEquiv x) := by
  have hmap : SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution T
      (D.rationalGroupScheme.affinePointMap f x) =
      D.rationalInvolution.pointsMap f.hom
        (SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution _ x) :=
    SchemeModel.affinePointsEquiv_naturality D.rationalBasis D.rationalInvolution f x
  refine hmap.trans ?_
  refine (congrArg (D.rationalInvolution.pointsMap f.hom)
    (D.rationalAffinePointsEquiv_rational x)).trans ?_
  exact pointsMap_diagonalPoints D.rationalInvolution f.hom _

/-- A rational point goes to the diagonal image of the corresponding rational similitude. -/
theorem adelicPointsContinuousEquiv_rational
    (x : RationalGroupPoints ℚ D.rationalGroupScheme) :
    D.adelicPointsContinuousEquiv (AdelicGroupPoints.rational ℚ _ x) =
      D.rationalDiagonal (D.rationalPointsEquiv x) := by
  have hinf : AdelicGroupPoints.infinite ℚ D.rationalGroupScheme
      (AdelicGroupPoints.rational ℚ _ x) =
      (D.rationalGroupScheme).affinePointMap
        (CommAlgCat.ofHom (Algebra.ofId ℚ (AdeleRing (𝓞 ℚ) ℚ)) ≫
          CommAlgCat.ofHom (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))) x := by
    rw [GroupScheme.affinePointMap_comp]
    rfl
  have hfin : AdelicGroupPoints.finite ℚ D.rationalGroupScheme
      (AdelicGroupPoints.rational ℚ _ x) =
      (D.rationalGroupScheme).affinePointMap
        (CommAlgCat.ofHom (Algebra.ofId ℚ (AdeleRing (𝓞 ℚ) ℚ)) ≫
          CommAlgCat.ofHom (AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))) x := by
    rw [GroupScheme.affinePointMap_comp]
    rfl
  rw [adelicPointsContinuousEquiv_apply, hinf, hfin]
  apply Prod.ext
  · have := D.finite_rat
    change D.rationalInvolution.pointsMap
        RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm.toAlgEquiv.toAlgHom
        (SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
          (CommAlgCat.of ℚ (InfiniteAdeles ℚ)) _) = _
    rw [affinePointsEquiv_affinePointMap_rational, pointsMap_diagonalPoints]
    rfl
  · exact D.affinePointsEquiv_affinePointMap_rational _ x

/-- **Rational points**: the isomorphism carries the rational points onto the diagonal image of
`GG(ℚ)` in `GG(ℝ) × GG(𝔸_f)`. -/
theorem map_rationalSubgroup_adelicPointsContinuousEquiv :
    (AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme).map
        D.adelicPointsContinuousEquiv.toMulEquiv.toMonoidHom =
      D.rationalDiagonal.range := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨D.rationalPointsEquiv x, (D.adelicPointsContinuousEquiv_rational x).symm⟩
  · rintro ⟨γ, rfl⟩
    refine ⟨AdelicGroupPoints.rational ℚ _ (D.rationalPointsEquiv.symm γ), ⟨_, rfl⟩, ?_⟩
    change D.adelicPointsContinuousEquiv _ = _
    rw [adelicPointsContinuousEquiv_rational, MulEquiv.apply_symm_apply]

end Langlands.Shimura.CentralSimpleUnitaryData
