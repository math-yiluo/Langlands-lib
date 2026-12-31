import Langlands.Global.EvenOrthogonalChamberLocalization
import Langlands.Global.SplitBCPlaceIntertwining
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure
import Langlands.Automorphic.CuspidalWhittaker.AdelicCharacter

/-!
# Place measures for the same-Levi integral of quasi-split even special orthogonal groups

Separate a distinguished finite place, the archimedean places and the remaining
finite places in Arthur's integral (2.3.7), with the measure convention of
§2.3, pp. 82 and 85 of *The endoscopic classification of representations*.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal Langlands.PadicField.CanonicalLocalField

set_option autoImplicit false

namespace Langlands.Global.EvenOrthogonalGroupScheme

open _root_.Langlands.Global _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy
open _root_.Langlands.Endoscopy.GenericIntertwining _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Endoscopy.EvenOrthogonal.MatrixModel (Coord points)
open _root_.Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

variable {K : Type u} [Field K] [NumberField K] {m : ℕ} {d : Kˣ} {v : FinitePlace K}

/-- Local coordinates for the group and the Haar measure used for its
root integrals. The global discriminant in these coordinates is `dv * a²`. -/
structure FinitePlaceData (d : Kˣ) (v : FinitePlace K) where
  p : ℕ
  [hp : Fact p.Prime]
  F : PadicField.{u} p
  eF : F.Carrier ≃+* placeCompletion K (.inr v)
  heF : Continuous eF
  heF' : Continuous eF.symm
  dv : F.Carrierˣ
  a : F.Carrierˣ
  hd : eF ↑(dv * a ^ 2) = algebraMap K (placeCompletion K (.inr v)) d
  ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier
  μF : LocalFactor.PadicAbelian.SelfDualHaar (PadicField.canonicalTopologicalData F) ψ

attribute [local instance] FinitePlaceData.hp

variable (D : FinitePlaceData d v)

/-- The character in the chart is the local component of the standard
adelic character precomposed with multiplication by `b ∈ Kˣ`. -/
def FinitePlaceData.IsComponent (b : Kˣ) : Prop :=
  ∀ x : D.F.Carrier, D.ψ.toAddChar x =
    _root_.Langlands.Automorphic.CuspidalWhittaker.localCharacter K v
      (algebraMap K (placeCompletion K (.inr v)) b * D.eF x)

variable (m) in
/-- The map of the local model into the adelic group at `v`, including
the scaling on the binary plane. -/
def finitePlaceEmbedding : points m D.dv →* AdelicGroupPoints K (evenSO K m d) :=
  (ofPlace K (evenSO K m d) (.inr v)).comp
    (scaledPointsHomeomorph (m := m) (.inr v) D.eF D.heF D.heF' D.dv D.a D.hd).toMulEquiv.toMonoidHom

variable {c : EvenOrthogonal.Cuts m} {e e' : Coord m → ℤ}
  (he : IsChamberWeight K m d True c e) (he' : IsChamberWeight K m d True c e')

/-- The local quotient for the transition from `e` to `e'`. -/
abbrev LocalQuotient :=
  WeylQuotient (localChamberParabolic D.F D.dv c (fun x => -e x) he.isChamberLabel_neg).N
    (localChamberParabolic D.F D.dv c (fun x => -e' x) he'.isChamberLabel_neg).N 1

/-- Arthur's invariant measure on this quotient. -/
def localChamberMeasure : @Measure (LocalQuotient D he he') (borel _) :=
  evenOrthogonalArthurMeasure D.F m D.dv D.μF
    (localChamberParabolic D.F D.dv c (fun x => -e x) he.isChamberLabel_neg)
    (localChamberParabolic D.F D.dv c (fun x => -e' x) he'.isChamberLabel_neg)

/-- The mass of the image of those points of the target radical whose
global matrix at `v` stabilizes the standard lattice. -/
def localIntegralVolume : ℝ≥0∞ :=
  localChamberMeasure D he he'
    ((fun y => (Quotient.mk _ y : LocalQuotient D he he')) ''
      {y | scaledPointsHomeomorph (.inr v) D.eF D.heF D.heF' D.dv D.a D.hd
        (y : points m D.dv) ∈ integralSubgroup K m d v})

variable (K m d) in
/-- The adelic unipotent radical of the chamber `e`. -/
abbrev chamberUnipotentAdelicPoints (e : Coord m → ℤ) :
    Subgroup (AdelicGroupPoints K (evenSO K m d)) :=
  AdelicSubgroupPoints.adelicPoints K (evenSO K m d)
    (SubgroupFunctor.range
      (chamberUnipotentHom K m d True e ≫ chamberParabolicHom K m d True e))

variable (K m d) in
/-- The product of the archimedean groups inside the adelic group. -/
abbrev archimedeanSubgroup : Subgroup (AdelicGroupPoints K (evenSO K m d)) :=
  placeTrivialSubgroup K (evenSO K m d) (Set.range Sum.inr)

variable (K m d) in
/-- The restricted product of the finite groups away from `u`. -/
abbrev finiteAwaySubgroup (u : FinitePlace K) : Subgroup (AdelicGroupPoints K (evenSO K m d)) :=
  placeTrivialSubgroup K (evenSO K m d) (Set.range Sum.inl ∪ {Sum.inr u})

variable (K m d) in
/-- The quotient for the transition from `e` to `e'` inside `H`. -/
abbrev AwayQuotient (e e' : Coord m → ℤ) (H : Subgroup (AdelicGroupPoints K (evenSO K m d))) :=
  WeylQuotient ((chamberUnipotentAdelicPoints K m d e).subgroupOf H)
    ((chamberUnipotentAdelicPoints K m d e').subgroupOf H) 1

variable (u : FinitePlace K)

/-- The measure convention at finite places away from `u`. The invariant measure
is locally finite and its mass on the image of the integral points is the
finite product of the corresponding local masses. -/
def IsPinnedAwayMeasure (A : ∀ v : FinitePlace K, FinitePlaceData d v)
    (h : IsChamberWeight K m d True c e) (h' : IsChamberWeight K m d True c e')
    (mu : @Measure (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) (borel _)) : Prop :=
  letI : MeasurableSpace (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) := borel _
  (∀ x, MeasurePreserving (QuotientIntegration.rightTranslate _ x) mu mu) ∧
    IsFiniteMeasureOnCompacts mu ∧
    (∀ᶠ v : FinitePlace K in Filter.cofinite, localIntegralVolume (A v) h h' = 1) ∧
    mu ((fun y => (Quotient.mk _ y : AwayQuotient K m d e e' (finiteAwaySubgroup K m d u))) ''
      {y | ∀ v : FinitePlace K, v ≠ u →
        atPlace K (evenSO K m d) (.inr v) ((y : finiteAwaySubgroup K m d u) :
          AdelicGroupPoints K (evenSO K m d)) ∈ integralSubgroup K m d v}) =
      ∏ᶠ (v : FinitePlace K) (_ : v ≠ u), localIntegralVolume (A v) h h'

/-- Test the decomposition of the global measure on nonnegative measurable
functions invariant under left translation by the source radical. -/
def IsFubiniCompatible (U : FinitePlaceData d u)
    (h : IsChamberWeight K m d True c e) (h' : IsChamberWeight K m d True c e')
    (mu_inf : @Measure (AwayQuotient K m d e e' (archimedeanSubgroup K m d)) (borel _))
    (mu_fin : @Measure (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) (borel _)) : Prop :=
  letI : MeasurableSpace (LocalQuotient U h h') := borel _
  letI : MeasurableSpace (AwayQuotient K m d e e' (archimedeanSubgroup K m d)) := borel _
  letI : MeasurableSpace (AwayQuotient K m d e e' (finiteAwaySubgroup K m d u)) := borel _
  (∀ x, MeasurePreserving (QuotientIntegration.rightTranslate _ x) mu_inf mu_inf) ∧
  IsFiniteMeasureOnCompacts mu_inf ∧
  ∀ f : AdelicGroupPoints K (evenSO K m d) → ℝ≥0∞, Measurable f →
    (∀ n ∈ chamberUnipotentAdelicPoints K m d e, ∀ y, f (n * y) = f y) →
    ∫⁻ q, f (Quotient.out q : chamberUnipotentAdelicPoints K m d e')
      ∂intertwiningMeasure K (chamberParabolicHom K m d True e) (chamberUnipotentHom K m d True e)
        (chamberUnipotentHom K m d True e' ≫ chamberParabolicHom K m d True e')
        (innerAdelicPoint K (evenSO K m d) 1) =
    ∫⁻ q₁, ∫⁻ q₂, ∫⁻ q₃,
      f (finitePlaceEmbedding (m := m) U (Quotient.out q₁ : _) *
        (((Quotient.out q₂ : _) : archimedeanSubgroup K m d) : AdelicGroupPoints K (evenSO K m d)) *
        (((Quotient.out q₃ : _) : finiteAwaySubgroup K m d u) :
          AdelicGroupPoints K (evenSO K m d))) ∂mu_fin ∂mu_inf ∂localChamberMeasure U h h'

end Langlands.Global.EvenOrthogonalGroupScheme
