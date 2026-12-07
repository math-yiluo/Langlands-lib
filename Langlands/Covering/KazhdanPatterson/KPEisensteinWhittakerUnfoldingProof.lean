import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerStatement
import Langlands.Covering.KazhdanPatterson.BorelWhittakerEisensteinUnfolding
import Langlands.Covering.KazhdanPatterson.KPEisensteinAbsoluteConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelInvarianceProof

/-! # Proof of the unfolding of the Whittaker coefficient of the Kazhdan–Patterson Eisenstein series -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

/-- A group with a local homeomorphism to a locally compact space is weakly locally compact. -/
theorem weaklyLocallyCompactSpace_of_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] {π : X → Y} (hπ : IsLocalHomeomorph π) :
    WeaklyLocallyCompactSpace X := ⟨fun x => by
  obtain ⟨e, hx, -⟩ := hπ x
  obtain ⟨C, hCn, hCsub, hCc⟩ := local_compact_nhds (e.open_target.mem_nhds (e.map_source hx))
  refine ⟨e.symm '' C, hCc.image_of_continuousOn (e.continuousOn_symm.mono hCsub), ?_⟩
  have h := e.symm.image_mem_nhds (e.map_source hx) hCn
  rwa [e.left_inv hx] at h⟩

/-- The unfolding of the Whittaker coefficient of the Eisenstein series of Kazhdan and Patterson
in the range of absolute convergence. -/
theorem kpEisensteinWhittakerUnfolding : KPEisensteinWhittakerUnfolding.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hω hl hdom μ hμ ψ hψ hψK hψ1 f hf
  let _ := D.adelicTopology
  have _ := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : p.ker ≤ Subgroup.center D.cocycle.Extension := fun z hz =>
    Subgroup.mem_center_iff.mpr fun g =>
      (kpNumberFieldAdelicProjection_ker_commute D z (MonoidHom.mem_ker.mp hz) g).symm
  have hpow : ∀ z ∈ p.ker, z ^ n = 1 := fun z hz =>
    kpNumberFieldAdelicProjection_ker_pow D hA z (MonoidHom.mem_ker.mp hz)
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  have hloc := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph hloc
  let L := borelUnipotentSplitting hcent hpow hn hsurj
  have hL : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  have hLc : Continuous L.val := continuous_borelUnipotentSplitting hn hcent hpow hsurj hloc
  have hLrat : ∀ a : upperUnipotent r K, L.val (rationalUpperUnipotent a) = σ a.val :=
    borelUnipotentSplitting_rational hn hcent hpow U hsurj
  have hfB := kpEisensteinSectionsBorelInvariance K n r A D c hOpen hπ hA σ hσ ω f hf
  have habs : HasSummableBorelMajorants σ f := fun C hC =>
    kpEisensteinAbsoluteConvergence K n r A D c hOpen hπ hA σ hσ ε ω l hω hl hdom f hf C hC
  obtain ⟨hfc, -, -, -, hfu⟩ :=
    (mem_borelInducedFunctions _ _ _ _ _ f).mp (Submodule.mem_inf.mp hf).1
  constructor
  · have h := (borelConstantTerm_genuineEisensteinSeries U L.val f hfc μ hμ hL hLc hLrat hfB habs
      hn hcent hpow L.property hfu 1).1 Fin.revPerm
    refine h.congr (Eventually.of_forall fun Y => ?_)
    simp only [borelIntertwiningIntegrand, mul_one]
    rfl
  · refine (borelWhittakerCoefficient_genuineEisensteinSeries U L.val f hfc μ hμ hL hLc hLrat hfB
      habs hn hcent hpow L.property hfu ψ hψ hψK hψ1 1).trans ?_
    simp only [kpPlaceSetWhittakerIntegral, Set.mem_univ, Set.ofPred_true, Measure.restrict_univ]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp only [borelIntertwiningIntegrand, mul_one, one_mul]
    rfl

end Langlands.KazhdanPatterson
