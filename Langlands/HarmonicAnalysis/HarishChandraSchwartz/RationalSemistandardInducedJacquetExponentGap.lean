import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketPairing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSourceConstants
import Langlands.GroupScheme.Rational.SemistandardProperLeviRank
import Langlands.BruhatTits.Unipotent.CocharacterContraction
import Langlands.Representation.Exponents.Central

/-! # Nonunitary Jacquet exponents of induced discrete series along nonconjugate Levis -/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

private local instance exponentGapLeviAffine (p : SemistandardSpectralIndex i) :
    IsAffineHom (chosenLeviModel p).scheme.X.hom := (chosenLeviModel p).reductive.isAffineHom

set_option hygiene false in
local notation "rankLevi" p:max =>
  relativeRootRank (semistandardLeviSplitTorus p (chosenLeviModel p).represents)

/-- The normalized Jacquet module along the literal semistandard radical `radical q`
of the normalized parabolically induced representation from `levi p`. -/
abbrev inducedJacquetModule (p q : SemistandardSpectralIndex i)
    (B : SmoothRep.{0, u, uV} ℂ (levi p)) : SmoothRep.{0, u, max u uV} ℂ (levi q) :=
  (normalizedJacquetFunctor (radical q) (levi q) (isClosed_radical q)
    (decomposition q).levi_le_normalizer).obj
      ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj B)

/-- Uniform nonunitarity of the central exponents along a nonconjugate Levi of at most
the same relative semisimple rank, for the normalized representations induced from the
whole unitary unramified orbit of a discrete series and from their contragredients.

The bound is evaluated at the value `z` of the cocharacter defining `q` at a unit `t`
whose powers tend to zero; this point is central in `levi q` and contracts
`radical q`. -/
def InducedJacquetExponentGapStatement : Prop :=
  ∀ (hG : IsConnectedReductive G), IsMaximalSplitTorus i →
  ∀ (p q : SemistandardSpectralIndex i) (rq : CocharacterPresentation hG q),
    rankLevi q ≤ rankLevi p → ¬ WavePacketPairing.LevisConjugate p q →
  ∀ {A : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left]
    (a : A.toGrp ⟶ (chosenLeviModel p).scheme) (ha : IsSplitComponent a)
    [((chosenLeviModel p).splitCenter a).Normal]
    [MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    [BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
    (mu : Measure (levi p ⧸ (chosenLeviModel p).splitCenter a)) [mu.IsHaarMeasure]
    (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
    IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter a)
      ((chosenLeviModel p).splitCenter_le_center a ha) π.obj.representation mu →
  ∀ t : Fˣ, Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0) →
  ∀ z : Subgroup.center (levi q),
    ((z : levi q) : rationalPoints G) =
      BruhatTits.DynamicUnipotentContainment.cocharPoint rq.hom t →
  ∃ r : ℝ, r < 1 ∧
    ∀ (B : UnitaryOrbitRepresentative (chosenLeviModel p).normCharacters π)
      (χ : Subgroup.center (levi q) →* ℂˣ),
      (IsCentralExponent (inducedJacquetModule p q B.val.obj).representation χ ∨
        IsCentralExponent (inducedJacquetModule p q B.val.obj.contragredient).representation χ) →
      ‖(χ z : ℂ)‖ ≤ r

end Langlands.HarishChandraSchwartz.RationalSemistandard
