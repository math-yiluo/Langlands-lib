import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinAbsoluteConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelInvarianceProof
import Langlands.Covering.GenuineBorelEisensteinUnfolding
import Langlands.Global.AdelicGLTopology

/-! # The constant term of the Kazhdan–Patterson Eisenstein series -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

/-- The constant term along the Borel equals the finite Weyl sum of absolutely integrable
intertwining terms in the open convergence chamber. -/
theorem kpEisensteinConstantTerm : KPEisensteinConstantTermStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω exponent μ hchar hexp hdom hμ f hf g
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace (Adeles K) := borel _
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hp : IsLocalHomeomorph p := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  let : WeaklyLocallyCompactSpace D.cocycle.Extension := ⟨fun x => by
      obtain ⟨e, hx, _⟩ := hp x
      let : LocallyCompactSpace e.target := e.open_target.locallyCompactSpace
      let : LocallyCompactSpace e.source := e.toHomeomorphSourceTarget.locallyCompactSpace_iff.mpr inferInstance
      obtain ⟨C, hC, hCx⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : e.source)
      exact ⟨Subtype.val '' C, hC.image continuous_subtype_val,
        e.open_source.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hCx⟩⟩
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : p.ker ≤ Subgroup.center D.cocycle.Extension := by
    intro z hz
    exact Subgroup.mem_center_iff.mpr fun x => (kpNumberFieldAdelicProjection_ker_commute D z hz x).symm
  have hpow : ∀ z ∈ p.ker, z ^ n = 1 := kpNumberFieldAdelicProjection_ker_pow D hA
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  let L := borelUnipotentSplitting hcent hpow hn hsurj
  have hLc : Continuous L.val := continuous_borelUnipotentSplitting hn hcent hpow hsurj hp
  have hL : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  have hLrat (a : upperUnipotent r K) : L.val (rationalUpperUnipotent a) = σ a.val :=
    borelUnipotentSplitting_rational hn hcent hpow U hsurj a
  have hInd := (mem_borelInducedFunctions p U (kpPowerCenterPreimage D c)
    (kpPowerCenterPreimage_le_borelPreimage D c) ω f).mp hf.1
  have hRat := kpEisensteinSectionsBorelInvariance K n r A D c hOpen hπ hA σ hσ ω f hf
  have hMaj : HasSummableBorelMajorants σ f :=
    kpEisensteinAbsoluteConvergence K n r A D c hOpen hπ hA σ hσ ε ω exponent hchar hexp hdom f hf
  exact borelConstantTerm_genuineEisensteinSeries U L.val f hInd.1 μ hμ hL hLc hLrat hRat hMaj
    hn hcent hpow L.property hInd.2.2.2.2 g

end Langlands.KazhdanPatterson
