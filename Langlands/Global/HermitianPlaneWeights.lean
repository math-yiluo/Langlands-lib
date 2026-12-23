import Langlands.Global.HermitianPlaneTransport
import Langlands.Global.HermitianAxisTrace
import Langlands.Global.HermitianExtendedFibers
import Langlands.Global.FiberChart

/-! # Equality of finite plane orbit weights -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
open Set
open scoped NNReal
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
variable [IsSimpleRing D] {r : ℕ} (θ : AlgebraInvolution ℚ D) (c : ι → D)
    (l : Basis (Fin r) ℚ (rationalLevels θ))
local notation "Y" => (Fin r → Af)
local notation "τ" => θ.baseChange Af
local notation "L" => traceLevelLinear θ l Af
local notation "q" => finitePlaneLevelTuple θ c l
local notation "C" => (fun j => (1 : Af) ⊗ₜ[ℚ] c j)
local notation "z" => (fun i => (1 : Af) ⊗ₜ[ℚ] planeParameter θ i)

/-- Change of level coordinates induced by right multiplication and a shift. -/
def planeTraceTransport (t : Fˣ) (a : F) : Y ≃ₜ Y :=
  (FrameAxis.first.traceTwist θ l t⁻¹).toHomeomorph.trans (Homeomorph.addRight (L (a + τ a)))

variable {O : Subring (FiniteAdeles ℚ ⊗[ℚ] D)} {n : ℕ} {t : (FiniteAdeles ℚ ⊗[ℚ] D)ˣ}
    {u : ι → FiniteAdeles ℚ ⊗[ℚ] D} {J : AddSubgroup (Option ι → Option ι → FiniteAdeles ℚ ⊗[ℚ] D)}
    (H : IsPlaneCongruenceLevel (θ.baseChange (FiniteAdeles ℚ)) (fun j => (1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] c j) u O n J)
local notation "I" => frameScaledOrder O n
local notation "U" => planePivotRegion ι O n

theorem planeTraceTransport_apply (t : Fˣ) (a x : F) (hx : τ x = x) :
    planeTraceTransport θ l t a (L x) = L (τ (t:F) * x * (t:F) + (a + τ a)) := by
  change FrameAxis.first.traceTwist θ l t⁻¹ (L x) + L (a + τ a) = _
  rw [FrameAxis.traceTwist_traceLevelLinear _ _ _ _ hx, FrameAxis.twistLevel_apply,
    FrameAxis.rightFactor,inv_inv,← map_add]

omit [Fintype ι] in
include H in
theorem measurePreserving_planeTraceTransport (ht : IsPlaneLevelUnit O n t) (a : F)
    (hc : IsCompact (O : Set F)) (ho : IsOpen (O : Set F)) (ρ : Measure Y) [ρ.IsAddHaarMeasure] :
    MeasurePreserving (planeTraceTransport θ l t a) ρ ρ := by
  have h : IsComplementFrameTwist τ 1 1 t⁻¹ 1 O.toAddSubgroup :=
    ⟨one_mul _,by simp,by intros; simp,fun hx => O.mul_mem hx ht.symm.integral,
      by intro x hx; rw [inv_inv]; exact O.mul_mem hx ht.integral⟩
  have k : IsFrameCongruenceLevel τ (1:F) O.toAddSubgroup :=
    ⟨(τ).apply_one,H.stable,fun hx hy => O.mul_mem hx hy,by
      intro x y hx hy; rw [one_mul] at hy; exact O.mul_mem hx hy⟩
  exact (measurePreserving_add_right ρ (L (a + τ a))).comp
    (FrameAxis.first.measurePreserving_traceTwist θ l t⁻¹ h k k ρ hc ho)

variable [DecidableEq ι] (hc : ∀ i, θ (c i) = c i)
include H hc

omit [DecidableEq ι] in
theorem planeTransportChart {p : Af} {φ : F → F} (hφ : IsPlaneReciprocal τ p I φ)
    (hφc : Continuous φ) (ht : IsPlaneLevelUnit O n t) {a : F} (ha : a ∈ O) (hap : p • a = a)
    (hO : IsCompact (O : Set F)) (ho : IsOpen (O : Set F)) (hI : IsCompact (I : Set F))
    (hi : IsOpen (I : Set F)) (μ : Measure Xf) [μ.IsAddHaarMeasure] (ρ : Measure Y) [ρ.IsAddHaarMeasure] :
    IsFiberChart q μ ρ U (planeLevelTransport t φ a) (planeTraceTransport θ l t a) q (μ.restrict U) ρ 1 1 := by
  have hk := isCompact_planePivotRegion ι hO hI
  refine ⟨hk,isOpen_planePivotRegion ι ho hi,continuous_planeLevelTransport hφc _ _,?_,?_,?_,one_ne_zero⟩
  · intro v hv
    change L (planeValueOver θ c Af _) = planeTraceTransport θ l t a (L (planeValueOver θ c Af v))
    rw [planeTraceTransport_apply θ l t a _ (planeValueOver_fixed θ c hc Af v)]
    exact congrArg (L) (hφ.transport_value (c := C) ht hap hv)
  · have hm := ((ht.measurePreserving hO ho hφc a μ).restrict_preimage hk.measurableSet).map_eq
    rw [hφ.transport_preimage ht ha] at hm
    rwa [one_smul]
  · rw [one_smul]
    exact (measurePreserving_planeTraceTransport θ c l H ht a hO ho ρ).map_eq

theorem finitePlaneLevelTuple_orbit (i : rationalLevels θ) {v : Xf} (hv : v ∈ H.orbit (z i)) :
    q v = finiteRationalTuple θ l i := by
  apply (finitePlaneLevelTuple_eq_iff θ c l hc v i).mpr
  exact (H.orbit_value hv).trans (by
    dsimp only
    rw [AlgebraInvolution.baseChange_tmul, ← TensorProduct.tmul_add, ← TensorProduct.tmul_neg,
      planeParameter_level]; rfl)

variable {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}

/-- Equal masses at the two rational levels, using a complementary congruence
and the pivot condition on the remaining summand. -/
theorem IsNormalizedPlaneFamily.orbit_mass_eq (h : IsNormalizedPlaneFamily e θ c l dx dw dy ν)
    (hu : ∀ j, IsUnit (C j)) (hO : IsCompact (O : Set F)) (ho : IsOpen (O : Set F))
    (hI : IsCompact (I : Set F)) (hi : IsOpen (I : Set F)) {p : Af} (hp : HasPlanePivot p I)
    (hpp : p*p = p) (hpr : ∀ x ∈ I, p • x ∈ I) (ht : IsPlaneLevelUnit O n t)
    (i j : rationalLevels θ) (hb : z i ∈ O) (hd : z j ∈ O)
    (htw : p • (τ (t:F) * z i * (t:F) - z j) = τ (t:F) * z i * (t:F) - z j)
    (hm : MeasurableSet (H.orbit (z j))) : ν i (H.orbit (z i)) = ν j (H.orbit (z j)) := by
  have : ContinuousSMul Af F := IsModuleTopology.toContinuousSMul Af F
  obtain ⟨φ,hφc,hφ⟩ := hp.exists_reciprocal hpp hpr (fun _ => H.stable_scaled)
    (IsModuleTopology.continuous_of_linearMap (θ.baseChange Af).linear) hI hi
  obtain ⟨_,_,μ,ρ,ξ,_,_,hμ,hρ,_,_,_,hf,hξ,rfl⟩ := h
  let a := τ (τ (t:F) * z i * (t:F) - z j)
  have ha : a ∈ O := H.stable (O.sub_mem (H.integral_twist ht hb) hd)
  have hap : p • a = a := by unfold a; rw [← (τ).apply_smul,htw]
  have h₁ := planeTransportChart θ c l H hc hφ hφc ht ha hap hO ho hI hi μ ρ
  have h₂ : IsFiberChart q μ ρ U id (Homeomorph.refl Y) q (μ.restrict U) ρ 1 1 :=
    ⟨h₁.compact,h₁.openSet,continuous_id,fun _ _ => rfl,by simp,by simp,one_ne_zero⟩
  have hs : ∀ j, τ (C j) = C j := by intro k; rw [AlgebraInvolution.baseChange_tmul,hc]
  have he : (planeLevelTransport t φ a) ⁻¹' H.orbit (z j) = H.orbit (z i) :=
    H.transport_preimage hu hs hp hφ ht hb hd htw
  have hy : planeTraceTransport θ l t a (finiteRationalTuple θ l i) = finiteRationalTuple θ l j := by
    have hv : planeLevelVector τ (z i) ∈ H.orbit (z i) := ⟨1,H.subgroup.one_mem,rfl⟩
    rw [← finitePlaneLevelTuple_orbit θ c l H hc i hv,← h₁.intertwines _ (H.orbit_subset_region hb hv)]
    exact finitePlaneLevelTuple_orbit θ c l H hc j (show _ ∈ _ from (Set.ext_iff.mp he _).mpr hv)
  have hq := continuous_finitePlaneLevelTuple θ c l
  have hh := h₁.map_eq h₂ hξ hξ hq hq hq (y' := finiteRationalTuple θ l j) hy
  simp only [div_one,one_smul,Measure.map_id] at hh
  have hh' := congrArg (fun δ : Measure Xf => δ (H.orbit (z j))) hh
  dsimp only at hh'
  rw [Measure.map_apply h₁.continuous.measurable hm,he,restrict_apply (he ▸ h₁.continuous.measurable hm),
    restrict_apply hm,inter_eq_self_of_subset_left (H.orbit_subset_region hb),
    inter_eq_self_of_subset_left (H.orbit_subset_region hd)] at hh'
  exact hh'

end Langlands.Global.WeilSiegel
