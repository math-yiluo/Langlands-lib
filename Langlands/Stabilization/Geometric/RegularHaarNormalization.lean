import Langlands.Stabilization.Geometric.RegularStableComparison

/-! Changing a regular normalization to the Haar product convention. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj NNReal

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift DistributionBasis Ordinary.RationalTest
open Langlands.Stabilization.Geometric.Descent
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  orbitMeasurableSpace orbitBorelSpace orbitSnd orbitLC orbitT2

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T} {δ : ζ.RegularStableClass V}

namespace DistributionBasis

/-- Keep the representatives while changing the quotient measures. -/
def RegularLifts.remeasure (L : RegularLifts δ) (m : ∀ c, QuotientMeasure (L.point c)) :
    RegularLifts δ := {L with measure := m}

theorem OrbitalRatio.rescale_exact {j : M.Indices V} {x : W.domain V j}
    {m : QuotientMeasure x} {c : ζ.OrbitalClass V} {a : ℂˣ} (ha : B.OrbitalRatio c m a)
    (n : QuotientMeasure x) : B.OrbitalRatio c n (scaleUnit n m * a) := by
  refine ⟨ha.represents,?_,?_⟩
  · intro f
    rw [orbitalScale_spec n m]
    exact (ha.integrable f).smul_measure_nnreal
  · intro f
    have he : OrbitalLift.value n f = (scaleUnit n m : ℂ) * OrbitalLift.value m f := by
      rw [LocalDescendant.orbitalLift_value_eq,LocalDescendant.orbitalLift_value_eq,
        orbitalScale_spec n m,integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul]
      rfl
    rw [he,ha.value_eq,Units.val_mul,mul_assoc]

variable (N : B.RegularNormalization) (δ : ζ.RegularStableClass V)
    (m : ∀ c, QuotientMeasure ((N.lifts δ).point c))

theorem RegularNormalization.kernel_iff_scale :
    B.RegularKernelAt ((N.lifts δ).remeasure m) ↔
      ∃ t : ℂˣ, ∀ c, scaleUnit (m c) ((N.lifts δ).measure c) = t := by
  rw [B.regularKernelAt_iff _ (N.hasIntegral δ)]
  obtain ⟨a,ha⟩ := N.orbitalRatio δ
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b*a⁻¹,fun c => ?_⟩
    rw [← ((ha c).rescale_exact (m c)).unique (hb c),mul_inv_cancel_right]
  · rintro ⟨t,ht⟩
    refine ⟨t*a,fun c => ?_⟩
    rw [← ht c]
    exact (ha c).rescale_exact (m c)

theorem RegularNormalization.remeasure_ratio
    (hk : B.RegularKernelAt ((N.lifts δ).remeasure m)) :
    B.CommonRatio ((N.lifts δ).remeasure m) := by
  obtain ⟨t,ht⟩ := (N.kernel_iff_scale δ m).mp hk
  intro k hc δ' e hg ho hs
  obtain ⟨a,ha⟩ := N.ratio δ k hc δ' e hg ho hs
  refine ⟨t*a,fun c f => ?_⟩
  have he : OrbitalLift.integral (m c) (k c) (hc c) (fun y => f.val ⟨_,y⟩) =
      (scaleUnit (m c) ((N.lifts δ).measure c) : ℂ) *
        OrbitalLift.integral ((N.lifts δ).measure c) (k c) (hc c) (fun y => f.val ⟨_,y⟩) := by
    unfold OrbitalLift.integral
    rw [orbitalScale_spec (m c) ((N.lifts δ).measure c),integral_smul_nnreal_measure,
      NNReal.smul_def,Complex.real_smul]
    rfl
  rw [ht c,ha c f,← mul_assoc,← Units.val_mul] at he
  exact he

end DistributionBasis

namespace HaarFamily
variable {P : HaarFamily W V}

/-- For each regular stable class the product measures realize a sum
vanishing on the kernel of that same class in the basis. -/
def MatchesBasis (P : HaarFamily W V) (B : DistributionBasis ζ V T) : Prop :=
  ∀ δ : ζ.RegularStableClass V, ∃ L : RegularLifts δ,
    (∀ c, P.At (L.measure c)) ∧ B.RegularKernelAt L

theorem OnLifts.matches {N : B.RegularNormalization} (hw : P.OnLifts N) : P.MatchesBasis B :=
  fun δ => ⟨N.lifts δ,hw δ,(B.regularKernelAt_iff _ (N.hasIntegral δ)).mpr (N.orbitalRatio δ)⟩

theorem MatchesBasis.at_original (hp : P.MatchesBasis B) (N : B.RegularNormalization)
    (δ : ζ.RegularStableClass V) :
    ∃ m : ∀ c, QuotientMeasure ((N.lifts δ).point c),
      (∀ c, P.At (m c)) ∧ B.RegularKernelAt ((N.lifts δ).remeasure m) := by
  obtain ⟨L,hm,hk⟩ := hp δ
  have h (c : ↥δ.orbits) : ∃ n : QuotientMeasure ((N.lifts δ).point c), P.At n := by
    have hx : (⟨(N.lifts δ).component c,((N.lifts δ).point c).val⟩ : M.Points V) ∈ c.val.val := by
      rw [← (N.lifts δ).represents]
      exact W.mem_orbit _ _ _
    obtain ⟨n,hn⟩ := L.move_offset T c (y := (N.lifts δ).point c) hx
    exact ⟨n,P.moved T (hm c) hn⟩
  choose m he using h
  exact ⟨m,he,hk.transfer (N.hasIntegral δ) hm he⟩

/-- The original basis, stably null space and representatives are unchanged. -/
theorem MatchesBasis.normalization (hp : P.MatchesBasis B) (N : B.RegularNormalization) :
    ∃ N' : B.RegularNormalization, P.OnLifts N' ∧
      ∀ δ, ∃ m, N'.lifts δ = (N.lifts δ).remeasure m := by
  choose m hm hk using hp.at_original N
  let L (δ : ζ.RegularStableClass V) := (N.lifts δ).remeasure (m δ)
  have hr (δ : ζ.RegularStableClass V) : B.CommonRatio (L δ) := N.remeasure_ratio δ (m δ) (hk δ)
  have hi (δ : ζ.RegularStableClass V) (c : ↥δ.orbits) (f : T.space) :=
    (((N.orbitalRatio δ).choose_spec c).rescale_exact (m δ c)).integrable f
  have hn (f : T.space) : f ∈ B.stablyNull ↔ ∀ δ, ∑ c, (L δ).value c f = 0 := by
    rw [N.kernel,B.mem_regularStableKernel]
    apply forall_congr'
    intro δ
    obtain ⟨a,ha⟩ := CommonRatio.value _ _ (hr δ)
    simp_rw [ha]
    rw [← Finset.mul_sum,mul_eq_zero,or_iff_right (Units.ne_zero a),regularStableSum,
      LinearMap.sum_apply,← Finset.sum_attach δ.orbits]
    rfl
  exact ⟨⟨L,hi,hr,hn⟩,hm,fun δ => ⟨m δ,rfl⟩⟩

theorem matchesBasis_iff (P : HaarFamily W V) (B : DistributionBasis ζ V T)
    (N : B.RegularNormalization) :
    P.MatchesBasis B ↔ ∃ N' : B.RegularNormalization, P.OnLifts N' := by
  constructor
  · intro hp
    obtain ⟨N',hw,_⟩ := hp.normalization N
    exact ⟨N',hw⟩
  · rintro ⟨N',hw⟩
    exact hw.matches

end HaarFamily
end Langlands.Stabilization.Geometric
