import Langlands.Stabilization.Spectral.CentralSplitSeparation
import Langlands.Stabilization.Spectral.TraceCriterionProof
import Langlands.Global.AdelicSpringerCentralCompactnessProof
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicNormOneCompactCover
import Langlands.Global.AdelicGroupParabolicSpectrumReduction
import Langlands.GroupScheme.Rational.CentralMaximalSplitParabolic
import Langlands.GroupScheme.Rational.FullParabolicLevi

/-! # The case of a central maximal split torus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u z

section Central

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {D : InductionData F G} {B : Datum D.hG A}
  {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G}
  (hi : IsMaximalSplitTorus i) (hc : IsCentral i)

include hi hc in
private theorem compact_quotient (hG : IsConnectedReductive G) : CompactSpace (CanonicalQuotient F G) := by
  have cover : HasCompactNormOneRationalCover G :=
    AdelicSiegelFactors.centralSplitCompactQuotient F G hG Z i hi hc
  let := cover.compactSpace
  exact (canonicalNormOneQuotientHomeomorph F G hG).compactSpace

include hi hc in
private theorem empty_family (hg : LeviHeight.IsGeometricTwist B.θ) (hω : Continuous B.ω)
    (hΓ : ∀ x ∈ AdelicGroupPoints.rationalSubgroup F G, B.ω x = 1) :
    Nonempty (ProperFamily D B Empty) := by
  refine ⟨{
    geometric := hg
    continuous := hω
    rational := hΓ
    M := fun e => nomatch e
    affine := fun e => nomatch e
    finiteType := fun e => nomatch e
    P := fun e => nomatch e
    proper := fun e => nomatch e
    covers := ?_
    Q := fun a => nomatch a.1
    transport := fun a => nomatch a.1
    conjugate := fun a => nomatch a.1
    normOne := fun e => nomatch e
    trivial := fun e => nomatch e }⟩
  intro P M _ _ _ p m hp hm hne
  have : IsIso p := hi.isIso_parabolic_of_isCentral hc D.hG hp
  have : IsIso m := hm.isIso_of_isIso_parabolic (p := p) D.hG
  exfalso
  apply hne
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, DFunLike.congr_fun (rational_naturality F M (m ≫ p)) x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, map_rational_inv_of_isIso (p := m ≫ p) x⟩

end Central

/-- Compactness supplies trace class. There are no proper induced sources. -/
theorem centralSplitSeparation : CentralSplitSeparationStatement.{u,z} := by
  intro F _ _ G _ _ _ A _ _ _ _ _ D B Z i hi hc hg hω hΓ
  let := compact_quotient hi hc D.hG
  obtain ⟨R⟩ := empty_family (D := D) hi hc hg hω hΓ
  obtain ⟨h, m, n, hs⟩ := traceCriterion.{u,0,z} R
  refine ⟨R, h, m, n, hs canonicalDiscreteTraceClass_of_compact (fun e => nomatch e), ?_⟩
  intro S s L V k hk
  unfold ProperFamily.orbitSum
  exact Finset.sum_eq_zero fun i _ => Empty.elim i.1

end Langlands.Stabilization.Spectral
