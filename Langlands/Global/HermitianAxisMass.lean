import Langlands.Global.HermitianAxisChart
import Langlands.Global.HermitianAxisTrace

/-! # Equality of the middle to first frame orbit ratios -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Langlands.Shimura Set Module MeasureTheory MeasureTheory.Measure
open scoped TensorProduct NNReal

namespace Langlands.Global.WeilSiegel

variable {R : Type} [CommRing R]

section General
variable {D Y : Type} [Ring D] [Algebra R D] [TopologicalSpace D] [IsTopologicalRing D]
    [ContinuousConstSMul R D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] [LocallyCompactSpace D]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    {σ : AlgebraInvolution R D} {a d b : Dˣ} {c e : R} {I : AddSubgroup D}
    {J J' : ℕ → AddSubgroup D} {μ μ' : Measure (D × D × D)} {ρ ρ' : Measure Y}
    {ν ν' : Y → Measure (D × D × D)}
    [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] [ρ.IsAddHaarMeasure] [ρ'.IsAddHaarMeasure]
    [∀ y, IsFiniteMeasureOnCompacts (ν y)] [∀ y, IsFiniteMeasureOnCompacts (ν' y)]
local notation "V" => (D × D × D)

/-- Real mass of the congruence orbit on its own level. -/
def FrameAxis.orbitMass (s : FrameAxis) (H : IsFrameCongruenceLevel σ a.val I)
    (L : D →+ Y) (ν : Y → Measure V) : ℝ := (ν (L (s.level a.val)) (s.orbit H)).toReal

namespace IsComplementFrameTwist

/-- The scale relating the two masses is common to both axes. -/
theorem orbitMass_scale (h : IsComplementFrameTwist σ a d b e I)
    (H : IsFrameCongruenceLevel σ a.val I) (K : IsFrameCongruenceLevel σ d.val I)
    (ha : IsFrameFiltrationAt σ a c e I J) (hd : IsFrameFiltrationAt σ d c e I J')
    (hc : IsCompact (I : Set D)) (ho : IsOpen (I : Set D)) (hσ : Continuous σ)
    (hk : ∀ s : FrameAxis, IsCompact (s.orbit K))
    (L : D →+ Y) (hL : Continuous L) (T : FrameAxis → Y ≃ₜ+ Y)
    (hT : ∀ s, MeasurePreserving (T s) ρ' ρ')
    (ht : ∀ s : FrameAxis, ∀ z, σ z = z → T s (L z) = L (s.twistLevel σ b z))
    (hf : HasContinuousFiberDensity (fun x => L (framePair σ a.val x x)) μ ρ ν)
    (hf' : HasContinuousFiberDensity (fun x => L (framePair σ d.val x x)) μ' ρ' ν') :
    ∃ k : ℝ, 0 < k ∧ ∀ s : FrameAxis, k * s.orbitMass H L ν = s.orbitMass K L ν' := by
  let ω := μ'.map (FrameAxis.weight d)
  have : ω.IsAddHaarMeasure := (FrameAxis.weight d).isAddHaarMeasure_map μ'
  have : (μ.map (FrameAxis.weight a)).IsAddHaarMeasure := (FrameAxis.weight a).isAddHaarMeasure_map μ
  let m := addHaarScalarFactor (μ.map (FrameAxis.weight a)) ω
  let n := addHaarScalarFactor ρ ρ'
  have hm : 0 < m := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hn : 0 < n := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hq (u : D) : Continuous (fun x : V => L (framePair σ u x x)) := by
    apply hL.comp (f := fun x => framePair σ u x x)
    unfold framePair; fun_prop
  refine ⟨↑(n/m),by positivity,fun s => ?_⟩
  have A := ha.fiberChart s hσ hc ho L μ ω ρ ρ' (m := m) (n := n)
    (isAddLeftInvariant_eq_smul _ _) (isAddLeftInvariant_eq_smul _ _) hm.ne'
  have A' := hd.fiberChart s hσ hc ho L μ' ω ρ' ρ' (m := 1) (n := 1)
    (one_smul _ _).symm (one_smul _ _).symm one_ne_zero
  have he (x : V) : L (s.deviation σ d e (s.twistCube σ b x)) = T s (L (s.deviation σ a e x)) := by
    rw [h.deviation_twistCube,ht s _ (s.deviation_symmetric σ a e ha.symm x)]
  have B := A.postcomp (L := (T s).toHomeomorph) (Q' := fun x => L (s.deviation σ d e x))
    (s.continuous_twistCube σ b) (h.measurePreserving_cube s H K ω hc ho) (hT s) he
  have hy : T s (-L (s.level a.val) + L (s.level a.val)) = -L (s.level d.val) + L (s.level d.val) := by
    rw [neg_add_cancel,neg_add_cancel,map_zero]
  have hex := B.mass_eq A' hf hf' (hq _) (hq _) (hL.comp (s.continuous_deviation σ d e hσ))
    (y := L (s.level a.val)) (y' := L (s.level d.val)) hy
    (s.measurableSet_orbitTest σ d e hσ K (hk s)) (A := s.orbit H)
    (by rw [preimage_comp,h.preimage_orbitTest s H K,ha.preimage_orbitTest s H])
    (hd.preimage_orbitTest s K)
  simpa only [one_div,inv_one,NNReal.coe_one,one_mul,FrameAxis.orbitMass] using hex

end IsComplementFrameTwist
end General

section Trace
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
    [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [TopologicalSpace (R ⊗[ℚ] B)] [IsModuleTopology R (R ⊗[ℚ] B)]
    [IsTopologicalRing (R ⊗[ℚ] B)] [T2Space (R ⊗[ℚ] B)]
    [SecondCountableTopology (R ⊗[ℚ] B)] [LocallyCompactSpace (R ⊗[ℚ] B)]
    [MeasurableSpace (R ⊗[ℚ] B)] [BorelSpace (R ⊗[ℚ] B)]
    {r : ℕ} (σ : AlgebraInvolution ℚ B) (l : Basis (Fin r) ℚ (rationalLevels σ))
local notation "D" => (R ⊗[ℚ] B)
local notation "V" => (D × D × D)
local notation "Y" => (Fin r → R)
local notation "τ" => σ.baseChange R
local notation "L" => LinearMap.toAddMonoidHom (traceLevelLinear σ l R)

/-- The trace-coordinate ratio is invariant under a complementary twist, including
when one of the two projected masses vanishes. -/
theorem orbitMass_ratio_eq {a d b : Dˣ} {c e : R} {I : AddSubgroup D}
    {J J' : ℕ → AddSubgroup D} (h : IsComplementFrameTwist τ a d b e I)
    (H : IsFrameCongruenceLevel τ a.val I) (K : IsFrameCongruenceLevel τ d.val I)
    (ha : IsFrameFiltrationAt τ a c e I J) (hd : IsFrameFiltrationAt τ d c e I J')
    (hc : IsCompact (I : Set D)) (ho : IsOpen (I : Set D))
    (hk : ∀ s : FrameAxis, IsCompact (s.orbit K))
    {μ μ' : Measure V} {ρ ρ' : Measure Y} {ν ν' : Y → Measure V}
    [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] [ρ.IsAddHaarMeasure] [ρ'.IsAddHaarMeasure]
    [∀ y, IsFiniteMeasureOnCompacts (ν y)] [∀ y, IsFiniteMeasureOnCompacts (ν' y)]
    (hf : HasContinuousFiberDensity (fun x => L (framePair τ a.val x x)) μ ρ ν)
    (hf' : HasContinuousFiberDensity (fun x => L (framePair τ d.val x x)) μ' ρ' ν') :
    FrameAxis.middle.orbitMass H L ν / FrameAxis.first.orbitMass H L ν =
      FrameAxis.middle.orbitMass K L ν' / FrameAxis.first.orbitMass K L ν' := by
  have : ContinuousSMul R D := IsModuleTopology.toContinuousSMul R D
  obtain ⟨k,hk₀,he⟩ := h.orbitMass_scale H K ha hd hc ho
    (IsModuleTopology.continuous_of_linearMap (σ.baseChange R).linear) hk L
    (IsModuleTopology.continuous_of_linearMap (traceLevelLinear σ l R))
    (fun s => s.traceTwist σ l b) (fun s => s.measurePreserving_traceTwist σ l b h H K ρ' hc ho)
    (fun s _ hz => s.traceTwist_traceLevelLinear σ l b hz) hf hf'
  rw [← he,← he FrameAxis.first,mul_div_mul_left _ _ hk₀.ne']

end Trace
end Langlands.Global.WeilSiegel
