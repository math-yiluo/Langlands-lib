import Langlands.Stabilization.Geometric.RegularMeasuredRows

/-! A finite span comparison for normalization on the central height Hecke space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Langlands.Global Langlands.TraceFormula
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift DistributionBasis RegularLifts
attribute [local instance] Component.pointTopology partTopology orbitMeasurableSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V} {hz : ∀ j z, W.embedAt V j z ∈ W.domain V j}
    {K : ArchCompact W V}
    (B : DistributionBasis ζ V (hecke ζ V hV hz K))
    (L : ∀ δ : ζ.RegularStableClass V, RegularLifts δ)
    (ho : ∀ (δ : ζ.RegularStableClass V) (c : ↥δ.orbits), B.HasOrbitalIntegral c.val)

namespace DistributionBasis

/-- Finite linear combinations of the basis-normalized regular sums. -/
def regularSumSpan := Submodule.span ℂ (Set.range B.regularStableSum)

include ho in
theorem regularStableSum_weighted : ∃ r : Label ζ V → ℂˣ,
    B.regularStableSum = weighted hV hz K L r ∧
    ∀ b : Label ζ V, B.OrbitalRatio b.2.val ((L b.1).measure b.2) (r b)⁻¹ := by
  let t (b : Label ζ V) := (ho b.1 b.2).ratio ((L b.1).point_mem b.2) ((L b.1).measure b.2)
  have ht (b : Label ζ V) : B.OrbitalRatio b.2.val ((L b.1).measure b.2) (t b) :=
    (ho b.1 b.2).spec ((L b.1).point_mem b.2) ((L b.1).measure b.2)
  refine ⟨fun b => (t b)⁻¹,?_,fun b => by rw [inv_inv]; exact ht b⟩
  funext δ
  apply LinearMap.ext
  intro f
  rw [regularStableSum,← Finset.sum_attach δ.orbits,Finset.attach_eq_univ,weighted,
    LinearMap.sum_apply,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  change _ = ((t ⟨δ,c⟩)⁻¹ : ℂˣ).val * (L δ).value c f
  rw [RegularLifts.value,(ht ⟨δ,c⟩).value_eq f,Units.val_inv_eq_inv_val,inv_mul_cancel_left₀ (t _).ne_zero]

include ho in
theorem regularStableSum_independent : LinearIndependent ℂ B.regularStableSum := by
  obtain ⟨P,hp⟩ := HaarFamily.nonempty_complete W V
  obtain ⟨r,e,_⟩ := B.regularStableSum_weighted
    (fun δ => HaarFamily.liftsAt hV (hp.regularImages ζ) δ 1) ho
  rw [e]
  exact weighted_independent _ _ _ _ _

include ho in
theorem regularKernelAt_iff_mem (δ : ζ.RegularStableClass V) :
    B.RegularKernelAt (L δ) ↔ RegularArgument.expand ζ hV hz K (L δ).row ∈ B.regularSumSpan := by
  obtain ⟨r,he,hr⟩ := B.regularStableSum_weighted L ho
  rw [B.regularKernelAt_iff _ (ho δ),regularSumSpan,he,← weighted_one,weighted_mem_span_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun c => by rw [(ha c).unique (hr ⟨δ,c⟩),inv_mul_cancel]; rfl⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,fun c => ?_⟩
    have e : a = (r ⟨δ,c⟩)⁻¹ := eq_inv_of_mul_eq_one_left (ha c).symm
    rw [e]
    exact hr ⟨δ,c⟩

end DistributionBasis

namespace HaarFamily
variable {P : HaarFamily W V} (hP : P.RegularImages ζ)

/-- The kernel of the measured regular sums for one choice of offsets. -/
def measuredKernel (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hz : ∀ j z, W.embedAt V j z ∈ W.domain V j) (K : ArchCompact W V)
    (hP : P.RegularImages ζ) (z : ζ.RegularStableClass V → W.Points V) :=
  ⨅ δ, LinearMap.ker (RegularArgument.expand ζ hV hz K (liftsAt hV hP δ (z δ)).row)

include ho in
theorem matchesBasis_iff_span (z : ζ.RegularStableClass V → W.Points V) :
    P.MatchesBasis B ↔ ∀ δ, RegularArgument.expand ζ hV hz K (liftsAt hV hP δ (z δ)).row ∈
      B.regularSumSpan := by
  let A := fun δ => liftsAt hV hP δ (z δ)
  constructor
  · intro h δ
    obtain ⟨R,hm,hk⟩ := h δ
    exact (B.regularKernelAt_iff_mem A ho δ).mp
      (hk.transfer (ho δ) hm (liftsAt_normalized hV hP δ (z δ)))
  · intro h δ
    exact ⟨A δ,liftsAt_normalized hV hP δ (z δ),(B.regularKernelAt_iff_mem A ho δ).mpr (h δ)⟩

include ho in
theorem measuredKernel_eq (z : ζ.RegularStableClass V → W.Points V) (hm : P.MatchesBasis B) :
    measuredKernel hV hz K hP z = B.regularStableKernel := by
  unfold measuredKernel regularStableKernel
  refine iInf_congr fun δ => ?_
  obtain ⟨R,hR,hk⟩ := hm δ
  let A := liftsAt hV hP δ (z δ)
  have h : B.RegularKernelAt A := hk.transfer (ho δ) hR (liftsAt_normalized hV hP δ (z δ))
  obtain ⟨a,ha⟩ := (B.regularKernelAt_iff A (ho δ)).mp h
  ext f
  simp only [LinearMap.mem_ker]
  change RegularArgument.expand ζ hV hz K A.row f = 0 ↔ _
  rw [expand_row,regularStableSum,← Finset.sum_attach δ.orbits,Finset.attach_eq_univ,LinearMap.sum_apply]
  simp only [RegularLifts.value,fun c => (ha c).value_eq f,← Finset.mul_sum,
    mul_eq_zero,a.ne_zero,false_or]

/-- For complete central volumes, the comparison may be made at any fixed
reference offsets and the normalization requested at arbitrary new offsets. -/
theorem normalization_iff_span (hp : P.Complete) (hc : P.CentralImages)
    (u z : ζ.RegularStableClass V → W.Points V) :
    (∃ N : B.RegularNormalization, P.OnLifts N ∧ ∀ δ, (N.lifts δ).centralOffset = z δ) ↔
    (∀ (δ : ζ.RegularStableClass V) (c : ↥δ.orbits), B.HasOrbitalIntegral c.val) ∧
    B.stablyNull = measuredKernel hV hz K (hp.regularImages ζ) u ∧
    ∀ δ, RegularArgument.expand ζ hV hz K (liftsAt hV (hp.regularImages ζ) δ (u δ)).row ∈
      B.regularSumSpan := by
  rw [P.normalization_iff hp hc B z]
  constructor
  · rintro ⟨h,hb,hm⟩
    exact ⟨h,hb.trans (measuredKernel_eq B h (hp.regularImages ζ) u hm).symm,
      (matchesBasis_iff_span B h (hp.regularImages ζ) u).mp hm⟩
  · rintro ⟨h,hb,hs⟩
    have hm := (matchesBasis_iff_span B h (hp.regularImages ζ) u).mpr hs
    exact ⟨h,hb.trans (measuredKernel_eq B h (hp.regularImages ζ) u hm),hm⟩

end HaarFamily
end Langlands.Stabilization.Geometric
