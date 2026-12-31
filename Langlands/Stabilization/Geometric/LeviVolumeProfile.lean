import Langlands.Stabilization.Geometric.LeviAlignedMeasures

/-! # Positive volume factors on the ordinary terms of regular induction -/

noncomputable section
open Langlands.Global Langlands.HaarModulus
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v w r
namespace Langlands.Stabilization.Geometric
open GeometricTests LeviInduction OrbitalLift
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel
  ParabolicFactors.compactU

namespace LeviInduction.Integration
variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})

/-- The ratio of the induced measure to the target measure, multiplied by
the square root of the radical modulus. -/
def InducedVolume (i : I.M.G.Index) (x : I.sourceAt i) (m : QuotientMeasure x)
    (n : QuotientMeasure (inclusion i x).val) (q : ℝ≥0) : Prop :=
  let T := D.factors i h
  let Δ := restrictCharacter T.U T.M T.decomp.levi_le_normalizer
  ∃ a : ℝ≥0, a ≠ 0 ∧
    parabolicMeasure (m.onLevi (inclusion i)) (D.du i) (D.dk i) = (a : ℝ≥0∞) • n.image ∧
    q = NNReal.sqrt (Δ (inclusion i x) : ℝ≥0) * a

/-- Choose one pair of measures per ordinary source orbit, keeping the
two basis ratios fixed across the whole stable class. -/
def VolumeProfile (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V)
    (α β : ℂˣ) (q : ↥δ.orbits → ℝ≥0) : Prop :=
  ∀ b : ↥δ.orbits, ∃ (d : ↥ε.orbits) (i : I.M.G.Index) (x : I.sourceAt i)
      (m : QuotientMeasure x) (n : QuotientMeasure (inclusion i x).val),
    I.PairedRatios b.val d.val i x m n α β ∧ D.InducedVolume h i x m n (q b)

end LeviInduction.Integration
open LeviInduction.Integration

/-- Existence of volume factors on any regular match, and simultaneous
choice for the whole stable class. -/
def LeviVolumeProfileStatement : Prop :=
  LeviStableImageStatement.{u} → LeviRegularConjugacyStatement.{u} →
  LeviOrbitSeparationStatement.{u} → LeviCosetDescentStatement.{u} →
  LeviGaloisCosetStatement.{u} → FrameInnerChangeStatement.{u} →
  LeviIndexCoverageStatement.{u} → LeviFrameCoverageStatement.{u} →
  LeviOrbitFactorsStatement.{u} → LeviOrbitCoverageStatement.{u} →
  LeviAlignedMeasuresStatement.{u,v,w,r} →
  RationalRadicalConjugationStatement.{u} → StronglyRegularRadicalStatement.{u} →
  LeviRegularMatchStatement.{u,v,w,r} → ConjugacyMeasureStatement.{u} →
  ParabolicConjugacyMeasureStatement.{u} → ParabolicSingleOrbitStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (_ : I.M.D.RegularNormalization) (_ : A.D.RegularNormalization)
    (δ : I.M.ζ.RegularStableClass I.M.V) (ε : A.ζ.RegularStableClass A.V),
    I.MeetsAmbient δ ε →
    (∀ (b : ↥δ.orbits) (d : ↥ε.orbits) (i : I.M.G.Index) (x : I.sourceAt i)
      (m : QuotientMeasure x) (n : QuotientMeasure (inclusion i x).val) (α β : ℂˣ),
      I.PairedRatios b.val d.val i x m n α β →
      D.OrbitMatch b.val d.val i x (inclusion i x).val ∧ ∃ q, D.InducedVolume h i x m n q) ∧
    I.EqualOrbitCounts δ ε ∧ ∃ α β q, D.VolumeProfile h δ ε α β q

end Langlands.Stabilization.Geometric
