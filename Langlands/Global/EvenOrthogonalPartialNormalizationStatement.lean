import Langlands.Global.EvenOrthogonalInducedSlice
import Langlands.Global.EvenOrthogonalSphericalNormalizationStatement
import Langlands.Global.EvenOrthogonalPlaceIntertwining
import Langlands.Global.SplitBCPartialNormalizationStatement

/-!
# The partial Euler products for quasi-split even special orthogonal groups

Use the same parameter for the two directions. At the finite places away
from the distinguished place the residual parameter includes the possibly
ramified discriminant character. The additional twist in the factor formula
is zero since the Weil–Deligne pairs already carry the global twist.
-/

noncomputable section

universe u w y uP uA

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.GroupScheme _root_.Langlands.Automorphic.GroupSchemeFunctions
open _root_.Langlands.Endoscopy _root_.Langlands.Endoscopy.GenericIntertwining
open _root_.Langlands.Endoscopy.SplitBC.LeviBlocks
open _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Global.PositiveRealTorus
open _root_.Langlands.Analysis.Meromorphic
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.Endoscopy.GenericIntertwining.ClassicalWeight
open _root_.Langlands.Endoscopy.ClassicalTits _root_.Langlands.Endoscopy.Parameter
open _root_.Langlands.Endoscopy.Classification _root_.Langlands.Weil.Local
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord IsDiscriminantCharacter)
open _root_.Langlands.Global.ClassicalMatrixModel (blockCoweightPoint torusIndex)

attribute [local instance] FinitePlaceData.hp

local instance partialNormalizationGeneralLinearIsAffine (K : Type u) [Field K] (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of K)

local instance partialNormalizationGeneralLinearSmooth (K : Type u) [Field K] (m : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin m) (CommRingCat.of K)

variable {K : Type u} [Field K] [NumberField K] {m : ℕ} {d : Kˣ} {v : FinitePlace K}
  {c : EvenOrthogonal.Cuts m} {e e' : Coord m → ℤ}

/-- Local coordinates, a uniformizer, splitting data and factor conventions at
one finite place. In the split case the two choices of isotropic line agree. -/
structure SphericalPlaceData (d : Kˣ) (v : FinitePlace K) where
  chart : FinitePlaceData d v
  uniformizer : (v.adicCompletion K)ˣ
  ord : placeOrd v uniformizer.val = 1
  z : Option {r : chart.F.Carrier // r ^ 2 = chart.dv.val}
  eta : Option (Quadratic (localWeilGroup chart.F))
  disc : IsDiscriminantCharacter chart.F chart.dv eta
  L : Type u
  [field : Field L]
  [char : CharZero L]
  [alg : Algebra chart.F.Carrier L]
  ρ : L
  hρ : ρ ^ 2 = algebraMap chart.F.Carrier L chart.dv.val
  agree : ∀ r ∈ z, ρ = algebraMap chart.F.Carrier L r.val
  C : ArthurNormalization.Conventions.{u,w} chart.F (Correspondence.baseExtension chart.F)
  base : Correspondence.IsBaseCharacter chart.F chart.ψ C.ψ

attribute [local instance] SphericalPlaceData.field SphericalPlaceData.char SphericalPlaceData.alg

/-- The character including the residual half modulus, in the global matrix
coordinates. The square root in the chart must be scaled by `a` before transport. -/
def residualSatakeCharacter (B : SphericalPlaceData.{u,w} d v)
    (t : Fin (m + 1) → ℂˣ) : PlaceGroupPoints K (evenSO K m d) (.inr v) → ℂ :=
  match B.z with
  | none => outerSatakeCharacter K m d v (fun i => t i.castSucc)
  | some r => splitSatakeCharacter K m d v (B.chart.eF (r.val * B.chart.a.val)) t

/-- Combine the twisted block coordinates with the already twisted residual
coordinates, retaining the last axis of the binary plane. -/
def twistedSatakeParameter (he : IsChamberWeight K m d True c e)
    (B : SphericalPlaceData.{u,w} d v) (lam : ComplexCharacterParameter K (chamberParabolic K m d True e))
    (s : ∀ k : c.ends, Fin (c.width k) → ℂˣ) (tm : Fin (m - c.last + 1) → ℂˣ)
    (i : Fin (m + 1)) : ℂˣ :=
  match (cellEquiv (b := .sp) c.widen).symm (torusIndex .sp (m + 1) i) with
  | .inl x => s x.1 x.2 * parameterCharacter K (chamberParabolic K m d True e) lam
      (chamberLeviPoint he (blockCoweightPoint (c := c) v B.uniformizer x.1 x.2, 1))
  | .inr (.inl j) => if h : j.val < m - c.last + 1 then tm ⟨j.val, h⟩ else 1
  | .inr (.inr _) => 1

/-- Irreducible global inducing summands and their spherical eigencharacters, with the
residual twist tested on the entire minimal parabolic. This includes split
binary residual groups with a nontrivial character. -/
def IsSphericalLeviDatum (he : IsChamberWeight K m d True c e) (u : FinitePlace K)
    (B : ∀ v : FinitePlace K, SphericalPlaceData.{u,w} d v)
    (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (evenSO K (m - c.last) d) (.inr v)))
    (D : ∀ m : ℕ, GeneralLinearCuspidalData K m) (Pi : ∀ k : c.ends, Submodule ℂ (D (c.width k)).space)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ evenSO K (m - c.last) d)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (eT : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (evenSO K (m - c.last) d))).IsMulRightInvariant]
    (Pm : Submodule ℂ (QuotientL2 K (evenSO K (m - c.last) d) T i
      (positiveRationalQuotientHaarMeasure K (evenSO K (m - c.last) d) T i)))
    (s : ∀ (_ : FinitePlace K) (k : c.ends), Fin (c.width k) → ℂˣ)
    (tm : FinitePlace K → ComplexCharacterParameter K (chamberParabolic K m d True e) →
      Fin (m - c.last + 1) → ℂˣ) : Prop :=
  let νQ := positiveRationalQuotientHaarMeasure K (evenSO K (m - c.last) d) T i
  let R := quotientL2RightAction K (evenSO K (m - c.last) d) T i νQ
    (haarQuotientMeasureRightInvariant K (evenSO K (m - c.last) d) T i hi I eT hc)
  (∀ k, (D (c.width k)).IsIrreducibleSummand (Pi k)) ∧
    IsClosed (Pm : Set (QuotientL2 K (evenSO K (m - c.last) d) T i νQ)) ∧ Pm ≠ ⊥ ∧
    (∀ (g : AdelicGroupPoints K (evenSO K (m - c.last) d)), ∀ y ∈ Pm, R g y ∈ Pm) ∧
    (∀ Q : Submodule ℂ (QuotientL2 K (evenSO K (m - c.last) d) T i νQ), Q ≤ Pm →
      IsClosed (Q : Set (QuotientL2 K (evenSO K (m - c.last) d) T i νQ)) →
      (∀ (g : AdelicGroupPoints K (evenSO K (m - c.last) d)), ∀ y ∈ Q, R g y ∈ Q) →
        Q = ⊥ ∨ Q = Pm) ∧
    ∀ v : FinitePlace K, v ≠ u →
      (∀ k, HasSphericalEigencharacter
        (fun g x => (D (c.width k)).action
          (GeneralLinearCuspidalData.placeInclusion K (c.width k) v g) x)
        (FiniteAdelicGL.localIntegral K (c.width k) v).toSubgroup
        (GeneralLinear.upperTriangularSubgroup (c.width k) (v.adicCompletion K))
        (generalLinearSatakeCharacter v (s v k)) (Pi k : Set (D (c.width k)).space)) ∧
      HasSphericalEigencharacter
        (fun g x => R (ofPlace K (evenSO K (m - c.last) d) (.inr v) g) x)
        (Kf v) (placeMinimalParabolic K (m - c.last) d v)
        (residualSatakeCharacter (B v) (tm v 0))
        (Pm : Set (QuotientL2 K (evenSO K (m - c.last) d) T i νQ)) ∧
      ∀ lam, IsSphericalDatum (B v).chart.F (B v).chart.dv (B v).z (tm v lam) ∧
        ∀ g ∈ placeMinimalParabolic K (m - c.last) d v,
          residualSatakeCharacter (B v) (tm v lam) g =
            (parameterCharacter K (chamberParabolic K m d True e) lam
              (chamberLeviPoint he (1, ofPlace K (evenSO K (m - c.last) d) (.inr v) g)) : ℂ) *
            residualSatakeCharacter (B v) (tm v 0) g

/-- A family of pairs obtained from the spherical parameter, including the
quadratic character on the binary plane in the nonsplit case. -/
def IsSphericalBlockPair (B : SphericalPlaceData.{u,w} d v) (c : EvenOrthogonal.Cuts m)
    (t : Fin (m + 1) → ℂˣ)
    (pair : Weight (m + 1) → Pair.{u,w} B.chart.F (Correspondence.baseExtension B.chart.F)) : Prop :=
  ∃ X : Weight (m + 1) → Σ n : ℕ,
      LRep .nonarchimedean (ClassicalReflection.Tower.base B.chart.F) n,
    IsSphericalLeviParameter B.chart.F B.chart.dv c B.ρ B.eta t X ∧
    ArthurNormalization.BlockPairs
      (Even.level (⟨c, none⟩ : EvenOrthogonal.StandardFlag m B.chart.dv) B.ρ) X pair

/-- The forward Euler factor. Exchanging the local labels compensates for
passage to the dual in `artinFactorPair`. -/
def sphericalEulerFactor (B : SphericalPlaceData.{u,w} d v)
    (he : IsChamberWeight K m d True c e) (he' : IsChamberWeight K m d True c e')
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel .sp c.widen)).length →
      ClassicalTits.Lattice (m + 1))
    (pair : Weight (m + 1) → Pair.{u,w} B.chart.F (Correspondence.baseExtension B.chart.F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous) : ℂ :=
  chamberNormalizingFactor B.chart.F B.hρ B.C he'.isChamberLabel_neg he.isChamberLabel_neg wt pair cont

/-- Meromorphic continuation of the two partial Euler products over finite places
away from `u`, with convergence imposed in the respective regular regions. -/
def EvenOrthogonalPartialNormalizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (m : ℕ) (d : Kˣ)
    (c : EvenOrthogonal.Cuts m) (e e' : EvenOrthogonal.MatrixModel.Coord m → ℤ)
    (he : IsChamberWeight K m d True c e) (he' : IsChamberWeight K m d True c e')
    (A A' : CommGroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom (evenSO K m d).X.hom]
    (a : A.toGrp ⟶ standardLevi K m d True c)
    (r : ParabolicRootPresentation (chamberParabolicHom K m d True e) (chamberLeviHom he) a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (a' : A'.toGrp ⟶ standardLevi K m d True c)
    (r' : ParabolicRootPresentation (chamberParabolicHom K m d True e') (chamberLeviHom he') a')
    [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
    [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
    (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp)
    (u : FinitePlace K) (D : ∀ m : ℕ, GeneralLinearCuspidalData K m)
    (Pi : ∀ k : c.ends, Submodule ℂ (D (c.width k)).space)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ evenSO K (m - c.last) d)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (eT : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (evenSO K (m - c.last) d))).IsMulRightInvariant]
    (Pm : Submodule ℂ (QuotientL2 K (evenSO K (m - c.last) d) T i
      (positiveRationalQuotientHaarMeasure K (evenSO K (m - c.last) d) T i)))
    (rc : ℕ) (Nc : Fin rc → ℕ) (Pc : ∀ j, Submodule ℂ (D (Nc j)).space)
    (s : ∀ (_ : FinitePlace K) (k : c.ends), Fin (c.width k) → ℂˣ)
    (tm : FinitePlace K → ComplexCharacterParameter K (chamberParabolic K m d True e) →
      Fin (m - c.last + 1) → ℂˣ)
    (b : Kˣ) (B : ∀ v : FinitePlace K, SphericalPlaceData.{u,w} d v)
    (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (evenSO K (m - c.last) d) (.inr v)))
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel .sp c.widen)).length →
      ClassicalTits.Lattice (m + 1))
    (pair : ∀ (v : FinitePlace K) (_ : ComplexCharacterParameter K (chamberParabolic K m d True e)),
      Weight (m + 1) → Pair.{u,w} (B v).chart.F (Correspondence.baseExtension (B v).chart.F))
    (cont : ∀ v lam β, (pair v lam β).toFiniteRepresentation.IsContinuous),
    (∀ v, v ≠ u → (B v).chart.IsComponent b) →
    (∀ v, v ≠ u → IsPlaceSpecialMaximalCompact (m - c.last) d v (Kf v)) →
    {v : FinitePlace K | Kf v ≠ integralSubgroup K (m - c.last) d v}.Finite →
    IsGenericGlobalParameter.{u,y,uP,uA} K (m - c.last) d T i hi I eT hc u Kf Pm D rc Nc Pc →
    IsSphericalLeviDatum he u B Kf D Pi T i hi I eT hc Pm s tm →
    (∀ v, v ≠ u → ∀ lam, IsSphericalBlockPair (B v) c
      (twistedSatakeParameter he (B v) lam (s v) (tm v lam)) (pair v lam)) →
    ∃ (f f' : ComplexCharacterParameter K (chamberParabolic K m d True e) → ℂ)
      (Df Df' : Set (ComplexCharacterParameter K (chamberParabolic K m d True e))),
      IsMeromorphicInCoordinatesOn f Df ∧ IsMeromorphicInCoordinatesOn f' Df' ∧
      ∃ R : ℝ,
        (∀ lam, r.IsRegularParameter hA hT R lam →
          HasProd (fun v : {v : FinitePlace K // v ≠ u} =>
            sphericalEulerFactor (B v.1) he he' wt
              (pair v.1 lam) (cont v.1 lam)) (f lam)) ∧
        ∀ lam, r'.IsRegularParameter hA' hT' R
            (weylParameter (chamberLeviHom he) (𝟙 _) (chamberLeviProjection he') lam) →
          HasProd (fun v : {v : FinitePlace K // v ≠ u} =>
            sphericalEulerFactor (B v.1) he' he wt
              (pair v.1 lam) (cont v.1 lam)) (f' lam)

end Langlands.Global.EvenOrthogonalGroupScheme
