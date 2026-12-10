import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Covering.KazhdanPatterson.KPAdelicPowerCharacter
import Langlands.Covering.KazhdanPatterson.KPContinuedIntertwiningDerivatives
import Langlands.Covering.KazhdanPatterson.KPFixedLevelCompactControl
import Langlands.Covering.KazhdanPatterson.KPFixedLevelIntertwiningJointEvaluation

/-! # Continuity of composites of continued Kazhdan–Patterson intertwiners -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Set Topology
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Langlands.KazhdanPatterson

universe u

attribute [local instance] trivialCoefficientAction

/-- Continuity of the composition on the two common regular domains for all smooth
finite-level Kazhdan–Patterson sections. -/
theorem kpCoverSmoothCompositionContinuity : KPCoverSmoothCompositionContinuityStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε haar hε hhaar
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let p := kpNumberFieldAdelicProjection D
  let E := D.cocycle.Extension
  let := D.adelicTopology
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  let S := kpEisensteinSections D c σ hOpen hπ hA hσ
  intro ω l hω hl w ω₁ hconj w' f hf M₁ D₁ hM₁ hM₁S hM₁c MQ DQ hMQ hMQc ν₀ hν₀ hwν₀ g
  by_cases hr : 0 < r
  swap
  · have hr' : r = 0 := Nat.eq_zero_of_not_pos hr
    subst r
    exact continuous_of_discreteTopology.continuousAt
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  obtain rfl : ω₁ = kpEisensteinWeylCharacter D c σ hσ w ω :=
    (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ w ω ω₁).mp hconj
  let ω₁ := kpEisensteinWeylCharacter D c σ hσ w ω
  let l₁ (i : Fin r) := l (w⁻¹ i)
  have hl₁ : IsKPEisensteinExponent D c ω₁ l₁ := IsKPEisensteinExponent.weyl D c σ hσ hl w
  have hω₁ : IsKPEisensteinCharacter D c σ ε ω₁ :=
    IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω w
  have hfL : HasFiniteLevel p f :=
    ((mem_borelInducedFunctions p _ (kpPowerCenterPreimage D c)
      (kpPowerCenterPreimage_le_borelPreimage D c) ω f).mp (Submodule.mem_inf.mp hf).1).2.2.1
  have hlevel := hM₁c.hasUniformFiniteLevel hM₁ hp hfL
  let L := kpIntertwiningCommonLevel D f M₁ D₁
  have hL₁ := eventually_mem_kpIntertwiningCommonLevel D hp hfL hlevel
  have hproj (y : E) :
      AdelicGroupPoints.infinite K (kpLinearScheme K r) (linearSchemeProjection p y) = 1 ↔
        AdelicGL.infinite K r (p y) = 1 := by
    rw [← (GeneralLinearGroupPoints.infiniteHomeomorph K r).injective.eq_iff,
      GeneralLinearGroupPoints.infiniteHomeomorph_infinite,
      adelicHomeomorph_linearSchemeProjection, map_one]
  have hL : IsFiniteLevelSubgroup (linearSchemeProjection p) L := by
    refine ⟨fun y hy => (hproj y).mpr hy.1.1, ?_⟩
    exact ⟨_, hL₁, fun y hy hinf => hy ((hproj y).mp hinf)⟩
  have hML (ν : D₁) : IsRightInvariantUnder L (M₁ ν.val) :=
    fun y hy => hy.2.2 ν.val ν.property
  let hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  let hcalc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hsmooth
  let std := MatrixRepresentation.standard (Fin r) (CommRingCat.of K)
  have hstd : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  let R := (kpSectionGrowthExponent K l₁ : ℝ)
  let 𝒱 := kpFixedLevelSectionSpace D c hOpen hπ hA σ hσ ω₁ hsmooth hcalc std hr hstd R L
  let v (ν : D₁) : 𝒱 :=
    kpFixedLevelSectionSpace.ofSection D c hOpen hπ hA σ hσ hω₁ hl₁ hsmooth hcalc hr hstd L
      (M₁ ν.val) (hM₁S ν.val ν.property) (hML ν)
  have hMs (ν : Fin r → ℂ) (hν : ν ∈ D₁) : IsArchimedeanSmooth p (M₁ ν) :=
    ((mem_borelInducedFunctions p _ (kpPowerCenterPreimage D c)
      (kpPowerCenterPreimage_le_borelPreimage D c) ω₁ (M₁ ν)).mp
        (Submodule.mem_inf.mp (hM₁S ν hν)).1).2.1
  have hCoroot (i j : Fin r) (hij : i ≠ j) :
      ∃ liftCoroot : Ideles K →* kpPowerCenterPreimage D c,
        ∀ b, liftCoroot b = kpAdelicPowerCoroot D c hij b :=
    ⟨WeilHilbertSymbol.kpAdelicPowerCorootHom hζ c hc ρ hJ s hs hcoeff hij, fun _ => rfl⟩
  have hderiv := continuous_kpContinuation_envelopingDerivative D c hOpen hπ hA σ hσ hω hl
    hCoroot haar hhaar w hf M₁ D₁ hM₁ hMs hM₁c
  have hv : Continuous v := by
    apply kpFixedLevelSectionSpace.continuous_of_compactEnvelopingDerivatives D c hOpen hπ hA σ hσ
      hl₁ hsmooth hcalc hr hstd L v
    intro a C hC ν δ hδ
    change ∀ᶠ z in 𝓝 ν, ∀ y ∈ C,
      ‖envelopingDerivative p a (M₁ z.val) y - envelopingDerivative p a (M₁ ν.val) y‖ < δ
    apply hC.eventually_forall_of_forall_eventually
    intro y _
    have hc : Continuous (fun z : D₁ × E =>
        ‖envelopingDerivative p a (M₁ z.1.val) z.2 -
          envelopingDerivative p a (M₁ ν.val) z.2‖) :=
      ((hderiv a).sub ((hderiv a).comp (continuous_const.prodMk continuous_snd))).norm
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using hδ))
  let cw := kpWeylParameterHomeomorph w
  let Dom := D₁ ∩ cw ⁻¹' DQ
  have hDom : IsOpen Dom := (hM₁ 1).1.inter
    ((hMQ 0 (Submodule.zero_mem (S ω₁)) 1).1.preimage cw.continuous)
  have hνDom : ν₀ ∈ Dom := ⟨hν₀, hwν₀⟩
  let G := kpFixedLevelIntertwiningJointEvaluation D c hOpen hπ hA σ hσ hω₁ hl₁ haar hhaar
    hsmooth hcalc std hr hstd R L hL w' MQ hMQ hMQc g
  let pair (z : Dom) : DQ × 𝒱 := (⟨cw z.val, z.property.2⟩, v ⟨z.val, z.property.1⟩)
  have hpair : Continuous pair :=
    ((cw.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (hv.comp (continuous_subtype_val.subtype_mk _))
  have hcont : ContinuousOn (fun ν => MQ (M₁ ν) (kpWeylParameter w ν) g) Dom :=
    continuousOn_iff_continuous_domRestrict.mpr (G.continuous.comp hpair)
  exact (hcont ν₀ hνDom).continuousAt (hDom.mem_nhds hνDom)

end Langlands.KazhdanPatterson
