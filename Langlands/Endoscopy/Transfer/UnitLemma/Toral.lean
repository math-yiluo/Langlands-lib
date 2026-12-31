import Langlands.Endoscopy.Transfer.UnitLemma.Levi
import Langlands.Endoscopy.Transfer.UnitLemma.Reference
import Langlands.Endoscopy.TwistedTransferFactor.FactorLaws

/-! # Toral unit tests on the relevant twisted Levi spaces

The field `ToralFrame.P` is a geometric datum with the
torus correspondence. Both `ToralUnits` and `ToralComparisonStatement`
use these frames, including their separate unramified and reference conditions.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer Spherical TwistedTransferFactor
open LocalGalois.Separable HarmonicAnalysis GaloisPointComparison
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

section Data
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {α : G ≅ G} {D : Source α}
  {U : SourceLevel D}

/-- Coordinates for one elliptic toral datum and its auxiliary extension on
an inherited level. These tests leave the geometric construction of the
splitting and third terms separate. -/
structure ToralFrame (U : SourceLevel D) where
  M : GroupScheme (Spec (CommRingCat.of F))
  H : CommGroupScheme (Spec (CommRingCat.of F))
  J : CommGroupScheme (Spec (CommRingCat.of F))
  [ma : IsAffineHom M.X.hom]
  [ha : IsAffineHom H.toGrp.X.hom]
  [ja : IsAffineHom J.toGrp.X.hom]
  [mx : IsAffine M.X.left]
  [hx : IsAffine H.toGrp.X.left]
  [jx : IsAffine J.toGrp.X.left]
  [mf : LocallyOfFiniteType M.X.hom]
  [hf : LocallyOfFiniteType H.toGrp.X.hom]
  [jf : LocallyOfFiniteType J.toGrp.X.hom]
  β : M ≅ M
  T : Source β
  W : SourceLevel T
  levi : RelevantLevi U W
  source : UnramifiedSource W
  torus : IsSplitTorus (baseChanged F (inertiaFixedField F) H.toGrp)
  upstairs : IsSplitTorus (baseChanged F (inertiaFixedField F) J.toGrp)
  N : NormData β (Iso.refl H.toGrp)
  E : Auxiliary (Iso.refl H.toGrp) (Iso.refl J.toGrp)
  S : Stable E
  V : AuxiliaryLevel S
  target : TargetHyperspecial V
  projects : E.project '' (V.L : Set (rationalPoints J.toGrp)) = target.endoscopic.integralPoints
  measures : N.CompatibleMeasures T S
  P : GeometricDatum N E
  parameters : UnramifiedParameters P
  elliptic : P.datum.IsElliptic
  abelian : ∀ x y : P.datum.dual, x * y = y * x
  omega : T.ω = P.omega .prime
  lambda : S.χ = P.lambda .prime
  X : P.Terms
  localData : ∀ y : N.Pairs E, P.SourceData y.val.2
  normalized : ∀ y, (localData y).Normalized
  orbits : X.AlongOrbits localData
  o : N.Pairs E
  diagram : Reference source.toSourceHyperspecial target X o
  B : Factors N T S
  ratios : RelativeAgreement B.relative X.relativeTerms .prime
  value : B.Δ o = X.relativeTerms.II o
  A : Actions V

attribute [local instance] ToralFrame.ma ToralFrame.ha ToralFrame.ja ToralFrame.mx ToralFrame.hx
  ToralFrame.jx ToralFrame.mf ToralFrame.hf ToralFrame.jf

/-- The unit premise for every supplied realization, including the ambient
Levi when included among those realizations. -/
def ToralUnits (U : SourceLevel D) (family : Set (ToralFrame U)) : Prop :=
  ∀ t ∈ family, UnitMatches t.B t.W t.A

/-- Convolution at the two units, with the inverse character on the right. -/
def ToralFrame.unitActions (t : ToralFrame U) : Prop :=
  ∃ r, t.W.RightAction r ∧ PairMatches t.B t.W t.A r 1 1 ∧
    (∀ (h : t.W.algebra) y, r h y = ((t.T.ω ((rationalPoints.mapEquiv t.β).symm y))⁻¹ : ℂˣ).val *
      h ((rationalPoints.mapEquiv t.β).symm y)) ∧
    (∀ c z, z ∈ t.V.L → (t.A.right 1).val (t.E.includeCenter c * z) = ((t.S.χ c)⁻¹ : ℂˣ).val) ∧
    ((∀ c, t.E.includeCenter c = 1) → ∀ y, t.A.unit.val y =
      (t.V.L : Set (rationalPoints t.J.toGrp)).indicator (fun _ => (1 : ℂ)) y)

/-- Source sums with the toral stable integral evaluated, retaining the mass
of the quotient by the neutral stabilizer. -/
def ToralFrame.unitSums (t : ToralFrame U) : Prop :=
  ∀ δ : t.N.rows t.E, ∀ R : t.N.Representatives t.E δ.val,
    transferSum t.T (rawFactor t.B) δ.val R (t.W.test 1) =
      ((t.S.measures δ.val).ν.real Set.univ : ℂ) * t.A.unit.val δ.val.val

/-- Evaluate toral stable integrals and compare the family of unit premises
with the explicit source sums and the two spherical actions. -/
def ToralComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (α : G ≅ G) (D : Source α) (U : SourceLevel D) (_ : UnramifiedSource U)
    (family : Set (ToralFrame U)),
    (ToralUnits U family ↔ ∀ t ∈ family, t.unitActions) ∧
    (ToralUnits U family ↔ ∀ t ∈ family, t.unitSums) ∧
    ∀ t ∈ family,
      (Weighted.WaldspurgerGroupBound F G → Weighted.WaldspurgerGroupBound F t.M) ∧
      (∀ m, U.test 1 (t.levi.point m) = t.W.test 1 m) ∧
      ∀ (p : Regular (Iso.refl t.J.toGrp)) (R : StableRepresentatives (Iso.refl t.J.toGrp) p),
        R.reps = {p} ∧
        (∀ g : t.E.testSpace t.S.χ, stableOrbitalIntegral t.S p R g =
          ((t.S.measures p).ν.real Set.univ : ℂ) * g.val p.val) ∧
        (stableOrbitalIntegral t.S p R t.A.unit ≠ 0 ↔
          ∃ c, ∃ z ∈ t.V.L, t.E.includeCenter c * z = p.val) ∧
        (ToralUnits U family → p ∈ t.N.rows t.E → t.N.locus t.E p = ∅ →
          ¬ ∃ c, ∃ z ∈ t.V.L, t.E.includeCenter c * z = p.val)

end Data
end Langlands.Endoscopy.Transfer.UnitLemma
