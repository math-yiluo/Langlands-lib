import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationAssembly
import Langlands.Covering.KazhdanPatterson.KPCoverSmoothCocycleReduction
import Langlands.Covering.KazhdanPatterson.KPCoverSmoothConstantTermReduction

/-!
# Reduction of the continuation of the Kazhdan–Patterson Eisenstein series

Kazhdan–Patterson, *Metaplectic forms*, Theorem II.1.3 (first part), is the Library statement
`KPEisensteinContinuationStatement`. This module derives it from statements about all smooth
sections `𝓕₀(ω)` of the adelic Kazhdan–Patterson cover, in the form of Bernstein–Lapid,
Theorem 2.3:

* `kpEisensteinContinuation_of_smoothSections_cocycle`: `KPCoverSmoothSectionsStatement`
  (Theorem 2.3 (1), (3), (4), (6)) and `KPCoverSmoothIntertwiningCocycleStatement`
  (Theorem 2.3 (5)) imply `KPEisensteinContinuationStatement`;
* `KPEisensteinContinuationReductionStatement` and its proof
  `kpEisensteinContinuation_of_smoothSections_compositionContinuity`:
  `KPCoverSmoothSectionsStatement` and `KPCoverSmoothCompositionContinuityStatement` imply
  `KPEisensteinContinuationStatement`, through `kpCoverSmoothConstantTermStatement_of_smoothSections`
  and `kpCoverSmoothIntertwiningCocycleStatement_of_inputs`.

This file proves the implications only; it does not prove `KPCoverSmoothSectionsStatement`,
`KPCoverSmoothIntertwiningCocycleStatement` or `KPCoverSmoothCompositionContinuityStatement`.
-/

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Kazhdan–Patterson, Theorem II.1.3 (first part), from Bernstein–Lapid, Theorem 2.3 (1), (3),
(4), (6) (`KPCoverSmoothSectionsStatement`) and (5) (`KPCoverSmoothIntertwiningCocycleStatement`)
for all smooth sections of the adelic Kazhdan–Patterson cover. For each cover, character and
covolume-one Haar measure, the two continuation clauses (the Eisenstein clause without its
Fréchet form) and the functional equation of the first statement and the cocycle relation of
the second are the hypotheses of `kpEisensteinContinuationProperties_of_smoothSections`; the
clause on root-hyperplane singularities is not used. -/
theorem kpEisensteinContinuation_of_smoothSections_cocycle
    (hBL : KPCoverSmoothSectionsStatement.{u})
    (hCoc : KPCoverSmoothIntertwiningCocycleStatement.{u}) :
    KPEisensteinContinuationStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε μ hε hμ
  obtain ⟨hE, hM, hFE, -⟩ :=
    hBL K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ
  have hC := hCoc K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ
  refine kpEisensteinContinuationProperties_of_smoothSections _ c hOpen hπ _ _ _ ε μ hμ
    (fun ω l hω hl => ?_) hM hFE hC
  obtain ⟨Eis, U, h⟩ := hE ω l hω hl
  exact ⟨Eis, U, fun f hf => ⟨(h f hf).1, (h f hf).2.1⟩⟩

/-- Kazhdan–Patterson, Theorem II.1.3 (first part), follows from the meromorphic continuation and
functional equations for all smooth sections of the adelic Kazhdan–Patterson cover
(`KPCoverSmoothSectionsStatement`) together with the continuity of composites of continued
intertwining operators (`KPCoverSmoothCompositionContinuityStatement`). -/
def KPEisensteinContinuationReductionStatement : Prop :=
  KPCoverSmoothSectionsStatement.{u} → KPCoverSmoothCompositionContinuityStatement.{u} →
    KPEisensteinContinuationStatement.{u}

/-- The cocycle relation for all smooth sections follows from `KPCoverSmoothSectionsStatement`,
the continued Borel constant term (itself a consequence of `KPCoverSmoothSectionsStatement`) and
`KPCoverSmoothCompositionContinuityStatement`; with `KPCoverSmoothSectionsStatement` it gives
`KPEisensteinContinuationStatement`. -/
theorem kpEisensteinContinuation_of_smoothSections_compositionContinuity :
    KPEisensteinContinuationReductionStatement.{u} := fun hS hC =>
  kpEisensteinContinuation_of_smoothSections_cocycle hS
    (kpCoverSmoothIntertwiningCocycleStatement_of_inputs hS
      (kpCoverSmoothConstantTermStatement_of_smoothSections hS) hC)

end Langlands.KazhdanPatterson
