import Langlands.Endoscopy.Tempered.DiscriminantMassStatement
import Langlands.Endoscopy.Tempered.IncidentWeightProof

/-! # Conversion to a common Haar measure in the kernel coordinates -/

noncomputable section
open scoped Topology NNReal
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

namespace DiscriminantMass

private theorem linearAction {F Y G : Type*} [Field F] [AddCommGroup Y] [Module F Y]
    [Group G] [MulAction G Y] (β : BilinForm F Y) (hn : β.Nondegenerate)
    (ha : ∀ g : G, ∀ y z, β (g • y) (g • z) = β y z) (g : G) :
    ∃ l : Y ≃ₗ[F] Y, ∀ z, l z = g • z := by
  have he (x y : Y) (h : ∀ z, β x (g • z) = β y (g • z)) : x = y := by
    apply sub_eq_zero.mp
    apply hn.1
    intro t
    obtain ⟨z,rfl⟩ := (MulAction.surjective g) t
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  refine ⟨{ toEquiv := MulAction.toPerm g, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro y z
    change g • (y + z) = g • y + g • z
    apply he
    intro t
    rw [ha, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, ha]
  · intro a y
    change g • (a • y) = a • (g • y)
    apply he
    intro t
    rw [ha, map_smul β a, map_smul β a, LinearMap.smul_apply, LinearMap.smul_apply, ha]

theorem changeMeasure {G Y B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [TopologicalSpace Y] [MulAction G Y]
    [Zero B] [TopologicalSpace B] [MeasurableSpace B] {T : OrbitTerm μ Y} {e : Y → G}
    {C : B → Y} {db : Measure B} {v : ℂ} {κ : ℝ≥0}
    (h : T.FrameMass e C (κ • db) v) : T.FrameMass e C db (v * (κ : ℂ)) := by
  obtain ⟨m,bo,mm,dh,ih,ir,hco,W,hW,hm⟩ := h
  refine ⟨m,bo,mm,dh,ih,ir,hco,W,hW,fun S hS ho hc => ?_⟩
  rw [hm S hS ho hc, measureReal_nnreal_smul_apply, Complex.ofReal_mul, mul_assoc]

end DiscriminantMass

theorem discriminantMass : DiscriminantMassStatement := by
  intro F _ _ _ _ G _ _ _ _ _ μ Y _ _ _ _ _ _ B _ _ _ _ _ I _ _ ψ β d C b k db _ T e s v
    X γ c u w hs hn ha hsk hd hc hcoord hpow hr hD nγ hmass
  let : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
  let : IsModuleTopology F B := isModuleTopologyOfFiniteDimensional
  let : IsFiniteDimensionalOverLocalField F Y := ⟨inferInstance, inferInstance⟩
  let : IsFiniteDimensionalOverLocalField F B := ⟨inferInstance, inferInstance⟩
  have sγ : γ.IsSymm := ⟨fun t z => hs.eq (C X t) (C X z)⟩
  have hf := isSelfDualBicharacter_pairingCharacter ψ sγ nγ
  let κ := (Real.sqrt (bicharacterFourierConstant db (pairingCharacter ψ γ)))⁻¹.toNNReal
  have hκ : pairingSelfDualMeasure ψ γ = κ • db := selfDualMeasure_eq_smul hf db
  rw [hκ] at hmass
  refine ⟨v * (κ : ℂ), DiscriminantMass.changeMeasure hmass, ?_⟩
  intro x L hx hi hk hLo hLc hL q
  have hcl : x ∈ closure (frameDilationLocus β d c k X) := by
    refine closure_mono ?_ hx
    rintro _ ⟨p,rfl⟩
    obtain ⟨l,hl⟩ := DiscriminantMass.linearAction β hn ha p.2⁻¹
    refine ⟨u p.1,l,?_,?_,?_⟩
    · intro y z
      rw [hl, hl, ha]
    · intro z
      rw [hl, hl, hcoord]
    · intro i
      rw [hl, hpow]
  have hv := (incidentWeight ψ β d (fun y => (C y).toLinearMap) b k X x L hs hn hsk hd
    (fun _ => hc.clm_apply continuous_const) hk hi hr hcl hD hLo hLc hL).2
  change (pairingSelfDualMeasure ψ γ).real ((C x) ⁻¹' (L : Set Y)) = _ at hv
  rw [hκ, measureReal_nnreal_smul_apply] at hv
  have he := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let : (pairingSelfDualMeasure ψ β).IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure he
  have hm := (measureReal_ne_zero_iff hLc.measure_lt_top.ne).mpr
    (hLo.measure_pos (pairingSelfDualMeasure ψ β) ⟨0,L.zero_mem⟩).ne'
  have hKc := isCompact_preimage_of_injective (C x).toLinearMap hi hLc
  have hKo := hLo.preimage (C x).continuous
  have hb : db.real ((C x) ⁻¹' (L : Set Y)) ≠ 0 :=
    (measureReal_ne_zero_iff hKc.measure_lt_top.ne).mpr
      (hKo.measure_pos db ⟨0, by simp⟩).ne'
  have hq : q ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hm) (Complex.ofReal_ne_zero.mpr hb)
  refine ⟨hq, (div_eq_iff hq).mpr ?_⟩
  have hcplx := congrArg Complex.ofReal hv
  rw [Complex.ofReal_mul, Complex.ofReal_mul] at hcplx
  unfold q
  rw [← mul_div_assoc, eq_div_iff (Complex.ofReal_ne_zero.mpr hb), mul_assoc, mul_assoc]
  exact congrArg (v * ·) hcplx

end Langlands.Endoscopy.Tempered
