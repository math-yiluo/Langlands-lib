import Langlands.Stabilization.Spectral.HeckeSupport
import Langlands.Stabilization.Spectral.RankOneFixed
import Langlands.Stabilization.Spectral.ProperTrace

/-! # A criterion for absolute convergence at a fixed radius -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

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

universe u w

/-- Absolute summability of the radius expansion reduces to summability over
infinitesimal characters of finite sums of absolute main coefficients. The
proper contributions are absolutely summable under inducing trace estimates,
which hold in relative rank one. -/
def RadiusCriterionStatement : Prop :=
  ∀
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ) (h : ProperInputs.{w})
    [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))]
    (_ : HasOneSimpleRoot F G ∨
      ∀ l, CanonicalDiscreteTraceClass (R.P l).r.isCompatible.levi.isConnectedReductive)
    (S : Slice B) (C : ArchCartanFrame F G D.hsmooth) (L : AdelicLevels F G)
    (V : Finset (Langlands.Global.FinitePlace F)),
    let K := CanonicalSelectedTrace.outside (G := G) L.L V
    (∀ k, B.θ k ∈ K ↔ k ∈ K) → (∀ k ∈ K, B.ω k = 1) →
    ∀ {f : AdelicGroupPoints F G → ℂ}, IsRestrictedTensor D.hsmooth L.L V f →
    ∀ (hf : Integrable f Measure.haar) (t : ℝ),
    let label := heckeLabel D.hsmooth V (L.away V)
    let radius := infinitesimalRadius F G D.hsmooth C
    let pairs := {a | IsInvariantLabel V B.θ B.ω (label a) ∧ radius a.1 = t}
    let fibre := fun ν : CanonicalInfinitesimalCharacter F G D.hsmooth =>
      {i : pairs | i.val.1 = ν}
    let term := fun i : pairs => coefficient (label i.val) L.L V B
      (R.terms h (label i.val) L.L V) hf 0
    let main := fun i : pairs => ∫ p, operatorTrace (mainOp (label i.val) L.L V B hf p)
    let mass := fun ν => ∑' i : fibre ν, ‖main i.val‖
    ∃ hk : Integrable (fun g => B.splitTest f (g, 0)) S.measure,
      let rem := fun i : pairs => R.orbitSum h S (label i.val) L.L V hk
      (∀ i, term i = main i + rem i) ∧ Summable (fun i => ‖rem i‖) ∧
      (∀ ν, {i : fibre ν | main i.val ≠ 0}.Finite ∧ Summable (fun i : fibre ν => ‖term i.val‖)) ∧
      (Summable (fun i => ‖term i‖) ↔ Summable mass) ∧
      (Summable mass → ∀ s : Label F G D.hsmooth,
        let total := atRadius L.L V B (R.terms h s L.L V) hf (label '' Set.univ) radius t
        HasSum term total ∧ HasSum (fun ν => ∑' i : fibre ν, term i.val) total)

end Langlands.Stabilization.Spectral
