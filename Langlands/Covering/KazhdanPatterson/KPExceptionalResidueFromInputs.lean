import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalConstantTermHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Global.AdeleQuotientCompactProof

/-!
# The residues at the exceptional points from three analytic inputs

`KPExceptionalResidueStatement` follows from the equivariance of normalized limits
(`KPEisensteinLimitEquivarianceStatement`), the holomorphy of the normalized Borel constant term
near an exceptional point (`KPExceptionalConstantTermHolomorphyStatement`), and the constant-term
principle (`KPEisensteinConstantTermPrincipleStatement`).

* `kpExceptionalResidueStatement_of_inputs`: the derivation, with the three inputs as hypotheses.
* `KPExceptionalResidueFromInputs`, proved by `kpExceptionalResidueFromInputs`: the implication
  from the three input statements to `KPExceptionalResidueStatement`, as a proposition.
-/

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

/-- The residue properties at the exceptional points for the Hilbert-symbol cover follow from the
equivariance of normalized limits, the holomorphy of the normalized Borel constant term, and the
constant-term principle (applied with denominator `1`). -/
theorem kpExceptionalResidueStatement_of_inputs
    (hE : KPEisensteinLimitEquivarianceStatement.{u})
    (hCT : KPExceptionalConstantTermHolomorphyStatement.{u})
    (hP : KPEisensteinConstantTermPrincipleStatement.{u, u}) :
    KPExceptionalResidueStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  have hK : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  intro ω l hω hl hex χ hχ Λ hΛ Eis U hEis hmer
  refine kpExceptionalResidue_of_holomorphicNormalization
    (hE K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) hω hl hex hχ hΛ hEis hmer ?_
  intro C hCa hC f hf
  have hct := hCT K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε ω l hω hl hex χ hχ Λ hΛ
    Eis U hEis hmer C hCa hC f hf
  obtain ⟨W, hW, H, hd, heq, hsm⟩ := hP K n r (rootsOfUnity n K) _ c hOpen hπ _ _ _ ε ω l hω hl
    Eis U hEis hmer 0 C (fun _ => 1) hCa analyticAt_const
    (Frequently.of_forall fun _ => one_ne_zero) f hf (by
      obtain ⟨W, hW, hWH⟩ := hct
      refine ⟨W, hW, fun g => ?_⟩
      obtain ⟨h, hh, hhe⟩ := hWH g
      exact ⟨h, hh, fun ν hν _ => by rw [div_one]; exact hhe ν hν⟩)
  exact ⟨W, hW, H, hd, fun g ν hν => by simpa using heq g ν hν one_ne_zero, hsm⟩

/-- The existence and automorphy of the residues at the exceptional points
(`KPExceptionalResidueStatement`) follow from the equivariance of normalized limits
(`KPEisensteinLimitEquivarianceStatement`), the holomorphy of the normalized Borel constant term
near an exceptional point (`KPExceptionalConstantTermHolomorphyStatement`), and the constant-term
principle (`KPEisensteinConstantTermPrincipleStatement`). -/
def KPExceptionalResidueFromInputs : Prop :=
  KPEisensteinLimitEquivarianceStatement.{u} →
  KPExceptionalConstantTermHolomorphyStatement.{u} →
  KPEisensteinConstantTermPrincipleStatement.{u, u} →
  KPExceptionalResidueStatement.{u}

theorem kpExceptionalResidueFromInputs : KPExceptionalResidueFromInputs.{u} :=
  fun hE hCT hP => kpExceptionalResidueStatement_of_inputs hE hCT hP

end Langlands.KazhdanPatterson
