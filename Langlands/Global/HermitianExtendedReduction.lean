import Langlands.Global.HermitianExtendedDilation

/-! # Reduction of the extended Hermitian mass comparison to compact families -/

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
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise _root_.Topology
local notation "X" => planeSpaceOver ι D ℝ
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
open Langlands.Automorphic.CuspidalWhittaker
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
variable (θ : AlgebraInvolution ℚ D) (c : ι → D)

variable (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew) (dy : Measure (ℝ ⊗[ℚ] D)ˣ)
    (ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (m : rationalLevels θ → ℝ)
    (a : ℝ) (ξ ρ : Measure (adelicPlaneSpace ι D))

/-- A family of orbital measures at the finite places describes the real
projection on every compact subgroup, with temperate growth in each projection. -/
def HasPlaneBoxMeasures : Prop :=
  ∀ U : AddSubgroup Xf, IsCompact (U : Set Xf) →
    planeBoxMeasure ξ U = realPlaneMeasureSum θ c dx dw dy U ν m ∧
    (planeBoxMeasure ξ U).HasTemperateGrowth

/-- A general real test with a finite box cutoff. -/
def planeBoxTest (U : Set Xf) (φ : X → ℂ) : Z → ℂ :=
  (Prod.snd ⁻¹' U).indicator (φ ∘ Prod.fst)

/-- Difference of the integrals with respect to the two adelic measures. -/
def adelicPlaneDiscrepancy (Φ : Z → ℂ) : ℂ := (∫ p, Φ p ∂ξ) - ∫ p, Φ p ∂ρ

theorem integral_planeBoxTest (U : Set Xf) (hU : IsCompact U) {φ : X → ℂ}
    (hφ : StronglyMeasurable φ) :
    ∫ p, planeBoxTest U φ p ∂ξ = ∫ x, φ x ∂planeBoxMeasure ξ U := by
  rw [planeBoxTest, integral_indicator (measurable_snd hU.measurableSet), planeBoxMeasure,
    integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]
  rfl

theorem restrict_realPlaneMeasureSum (hc : ∀ i, θ (c i) = c i) (U : Set Xf) :
    (realPlaneMeasureSum θ c dx dw dy U ν m).restrict {p : X | IsUnit p.2.1} =
      realPlaneMeasureSum θ c dx dw dy U ν m := by
  have : Countable D := (Module.finBasis ℚ D).equivFun.injective.countable
  apply Measure.restrict_eq_self_of_ae_mem
  apply Measure.ae_sum_iff.mpr
  intro i
  exact ae_smul_measure ((ae_realPlaneMeasure θ c dx dw dy hc i).mono fun _ h => h.2) _

private theorem finite_compacts_of_temperate {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (h : μ.HasTemperateGrowth) :
    IsFiniteMeasureOnCompacts μ := by
  obtain ⟨k, hk⟩ := h.exists_integrable
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine lt_of_le_of_lt (measure_mono ?_)
    (hk.measure_ge_lt_top (by positivity : 0 < (1 + |R|) ^ (-(k : ℝ))))
  intro x hx
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right ((hR x hx).trans (le_abs_self R)) _) (by simp)
variable {G : Type*} [TopologicalSpace G]

/-- Each parameter has a neighborhood on which one compact finite subgroup
and one compact family of real Schwartz functions give majorants. -/
def LocallyPlaneBoxDominated (Ψ : G → Z → ℂ) (C : Set G) : Prop :=
  ∀ k ∈ C, ∃ V ∈ 𝓝[C] k, ∃ U : AddSubgroup Xf, IsCompact (U : Set Xf) ∧
    ∃ K : Set (SchwartzMap X ℂ), IsCompact K ∧
      ∀ g ∈ V, ∃ φ ∈ K, ∀ p, ‖Ψ g p‖ ≤ ‖compactOpenPlaneTest U φ p‖

variable [IsSimpleRing D] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (hθ : θ.IsSecondKind) (hc : ∀ i, θ (c i) = c i)
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c (FiniteAdeles ℚ) x = finiteLevel θ i)
    (hξ : HasPlaneBoxMeasures θ c dx dw dy ν m ξ)
    (hρ : HasPlaneBoxMeasures θ c dx dw dy ν (fun _ => a) ρ)

include hθ hc hν hξ hρ in
/-- On a compact parameter set local domination suffices for a uniform bound
on the discrepancy after any normalized real dilation of scale at least one. -/
theorem adelicPlaneDiscrepancy_bound_on_compact (Ψ : G → Z → ℂ)
    (C : Set G) (hC : IsCompact C) (hΨ : LocallyPlaneBoxDominated Ψ C) :
    ∃ M : ℝ, ∀ g ∈ C, ∀ t : ℝ, 1 ≤ t →
      ‖adelicPlaneDiscrepancy ξ ρ (adelicPlaneDilation θ t (Ψ g))‖ ≤ M := by
  refine hC.induction_on (p := fun S => ∃ M : ℝ, ∀ g ∈ S, ∀ t : ℝ, 1 ≤ t →
    ‖adelicPlaneDiscrepancy ξ ρ (adelicPlaneDilation θ t (Ψ g))‖ ≤ M)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨M, hM⟩
    exact ⟨M, fun g h => hM g (hST h)⟩
  · rintro S T ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨max M N, fun g h t ht => ?_⟩
    rcases h with h | h
    · exact (hM g h t ht).trans (le_max_left _ _)
    · exact (hN g h t ht).trans (le_max_right _ _)
  · intro k hk
    obtain ⟨V, hV, U, hU, K, hK, h⟩ := hΨ k hk
    obtain ⟨he, hg⟩ := hξ U hU
    obtain ⟨he', hg'⟩ := hρ U hU
    rw [he] at hg
    rw [he'] at hg'
    obtain ⟨M, hM⟩ := adelicPlaneDilation_bound θ c dx dw dy U ν m ξ he hθ hc hU hν hg K hK
    obtain ⟨N, hN⟩ := adelicPlaneDilation_bound θ c dx dw dy U ν (fun _ => a) ρ he' hθ hc hU hν hg' K hK
    refine ⟨V, hV, M + N, fun g hgv t ht => ?_⟩
    obtain ⟨φ, hφ, hdom⟩ := h g hgv
    exact (norm_sub_le _ _).trans (add_le_add (hM φ hφ (Ψ g) hdom t ht) (hN φ hφ (Ψ g) hdom t ht))

variable [Group G]

omit [TopologicalSpace G] in
private theorem left_invariant_closure (f : G → ℝ) (S : Set G)
    (hf : ∀ s ∈ S, ∀ g, f (s * g) = f g) : ∀ s ∈ Subgroup.closure S, ∀ g, f (s * g) = f g := by
  let H : Subgroup G := {
    carrier := {s | ∀ g, f (s * g) = f g}
    one_mem' := fun g => by simp
    mul_mem' := fun {s t} hs ht g => by rw [mul_assoc, hs, ht]
    inv_mem' := fun {s} hs g => by simpa using (hs (s⁻¹ * g)).symm }
  exact fun _ hs => ((Subgroup.closure_le _).mpr (show S ⊆ H from fun s h => hf s h)) hs

include hθ hc hν hξ hρ in
/-- A compact reduction for the real action, with unit scalars allowed,
forces equality of the weights at each level detected by the chosen box. -/
theorem mass_eq_of_planeReduction [Nonempty ι] (U : AddSubgroup Xf)
    (hU : IsCompact (U : Set Xf)) (ho : IsOpen (U : Set Xf)) (hm : ∀ i, 0 ≤ m i) (ha : 0 ≤ a)
    (S C : Set G) (hC : IsCompact C) (τ : ℝ → G) (b : ℝˣ → Dual ℝ A → G)
    (hcover : ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, ∃ γ ∈ Subgroup.closure S,
      ∃ r : ℝ, 1 ≤ r ∧ ∃ k ∈ C, b t u = γ * (τ r * k))
    (Ψ : SchwartzMap X ℂ → G → Z → ℂ)
    (hΨ : ∀ φ, LocallyPlaneBoxDominated (Ψ φ) C)
    (hb : ∀ φ, ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, Ψ φ (b t u) = planeBoxTest U (realPlaneAction θ c t u φ))
    (hτ : ∀ φ r, 1 ≤ r → ∀ k ∈ C, ∃ z : ℂ, ‖z‖ = 1 ∧
      Ψ φ (τ r * k) = z • adelicPlaneDilation θ r (Ψ φ k))
    (hinv : ∀ φ, ∀ s ∈ S, ∀ g, ‖adelicPlaneDiscrepancy ξ ρ (Ψ φ (s * g))‖ =
      ‖adelicPlaneDiscrepancy ξ ρ (Ψ φ g)‖)
    (i : rationalLevels θ) (hs : ∃ x ∈ (U : Set Xf), x ∈ (ν i).support)
    (hfin : ν i U ≠ ⊤) : m i = a := by
  obtain ⟨he, hg⟩ := hξ U hU
  obtain ⟨he', hg'⟩ := hρ U hU
  let := finite_compacts_of_temperate hg
  let := finite_compacts_of_temperate hg'
  refine mass_eq_of_realPlaneMeasures θ c dx dw dy U ν m a hθ hc hU ho hν hm ha
    (planeBoxMeasure ξ U) (planeBoxMeasure ρ U) ?_ ?_ ?_ i hs hfin
  · rw [he, restrict_realPlaneMeasureSum θ c dx dw dy ν m hc]
  · rw [he', restrict_realPlaneMeasureSum θ c dx dw dy ν (fun _ => a) hc]
  intro φ
  obtain ⟨M, hM⟩ := adelicPlaneDiscrepancy_bound_on_compact θ c dx dw dy ν m a ξ ρ
    hθ hc hν hξ hρ (Ψ φ) C hC (hΨ φ)
  refine ⟨M, fun t ht u => ?_⟩
  have hφ := (realPlaneAction_continuous θ c t u φ.continuous).stronglyMeasurable
  unfold realPlaneDiscrepancy
  rw [← integral_planeBoxTest ξ U hU hφ, ← integral_planeBoxTest ρ U hU hφ]
  change ‖adelicPlaneDiscrepancy ξ ρ (planeBoxTest U (realPlaneAction θ c t u φ))‖ ≤ M
  obtain ⟨γ, hγ, r, hr, k, hk, heq⟩ := hcover t ht u
  obtain ⟨z, hz, hphase⟩ := hτ φ r hr k hk
  have hleft := left_invariant_closure
    (fun g => ‖adelicPlaneDiscrepancy ξ ρ (Ψ φ g)‖) S (hinv φ) γ hγ (τ r * k)
  rw [← hb φ t ht u, heq, hleft, hphase]
  simp only [adelicPlaneDiscrepancy, Pi.smul_apply, integral_smul, ← smul_sub, norm_smul, hz, one_mul]
  exact hM k hk r hr

end Langlands.Global.WeilSiegel
