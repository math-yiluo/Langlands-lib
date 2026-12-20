import Langlands.Global.HermitianExtendedUniform

/-! # Equality of weights in a Hermitian plane measure comparison -/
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
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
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
open Filter Metric
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩
private local instance : ContinuousSMul Af F := IsModuleTopology.toContinuousSMul Af F
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : SigmaCompactSpace Z := inferInstance
private local instance : SigmaFinite (planeHaar e) := inferInstance
private local instance : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
private local instance : MeasurableNeg Z := ⟨continuous_neg.measurable⟩
private local instance : (planeHaar e).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
private local instance : (planeHaar e).IsNegInvariant := IsAddHaarMeasure.isNegInvariant_of_regular _
variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "G" => adelicPlaneIsometries θ c
local notation "Λ" => planeVectorLattice ι D
local notation "T" => adelicPlaneAction θ c
local notation "sd" => planeIsometryDomain θ c
local notation "P" => adelicPlanePairing θ c
local notation "Q" => adelicPlanePhase θ c
local notation "μ₀" => planeHaar e
local notation "FT" => phaseFourier μ₀ P
attribute [local instance] planeIsometriesOver_locallyCompact
private local instance : SecondCountableTopology G := by infer_instance
private local instance : BorelSpace G := by infer_instance
private local instance : MeasurableMul₂ G := ContinuousMul.measurableMul₂
private local instance : MeasurableInv G := ContinuousInv.measurableInv
variable (μ : Measure (adelicPlaneIsometries θ c))
local notation "η" => μ.restrict (sd)
local notation "ξ" => planeThetaMeasure θ c μ

private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
variable {r : ℕ} [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (b : Basis (Fin r) ℚ (rationalLevels θ))
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩
local notation "χ" => quotientCharacter ℚ (standardCharacter ℚ) standardCharacter_standard r

/-- The character on the level quotient attached to a rational functional. -/
def planeRationalCharacter (u : Dual ℚ D) : C(RowQuotient ℚ r, ℂ) :=
  χ (levelFrequencyRow θ b (rationalModulationParameter θ b u))

theorem planeRationalCharacter_zero (u : Dual ℚ D) :
    planeRationalCharacter θ b u (matrixQuotientMap 0) = 1 := by
  rw [planeRationalCharacter,quotientCharacter_mk]
  simp [pairingCharacter]

include hc in
theorem planeRationalCharacter_apply (u : Dual ℚ D) (x : Z) :
    planeRationalCharacter θ b u (planeLevelClass θ c b x) =
      (planeModulationCharacter θ c (u.baseChange ℝ) (u.baseChange Af) x : ℂ) := by
  let z := planeValueOver θ c ℝ x.1
  let w := planeValueOver θ c Af x.2
  let y := rationalModulationParameter θ b u
  rw [planeRationalCharacter,planeLevelClass,quotientCharacter_mk]
  change standardCharacter ℚ (∑ i, joinAdele (traceLevelTuple θ b ℝ z i, traceLevelTuple θ b Af w i) *
    algebraMap ℚ (Adeles ℚ) (b.equivFun y i)) = _
  rw [← joinAdele_dot,← traceLevelTuple_dot,← traceLevelTuple_dot,joinAdele_character]
  unfold y
  rw [← frameModulationParameter_rational,← frameModulationParameter_rational,
    frameModulationParameter_trace θ b ℝ (u.baseChange ℝ) (planeValueOver_fixed θ c hc ℝ x.1),
    frameModulationParameter_trace θ b Af (u.baseChange Af) (planeValueOver_fixed θ c hc Af x.2)]
  rfl

variable [Nonempty ι] [μ.IsHaarMeasure] (hd : ∀ t : D, t ≠ 0 → IsUnit t) (hθ : θ.IsSecondKind)
    {ρ : Measure (adelicPlaneSpace ι D)} (hρ : IsPlanePhaseMeasure e θ c μ ρ)
    (hξ : IsFiniteMeasureOnCompacts (planeThetaMeasure θ c μ))
local notation "W" => PlaneWignerSpace e θ c
local notation "J" => Equiv.Perm W
local notation "w₀" => planeWignerFourier e θ c hc hu
local notation "n₀" => planeRationalModulation e θ c hc b
local notation "l₀" => planeWignerLevi e θ c
local notation "τ" => planeWignerScale e θ c hθ
local notation "B₀" => planeWignerAction e θ c hc b hθ
local notation "Δ" => adelicPlaneDiscrepancy (ξ) ρ

include hc hu hd hθ hρ in
theorem IsPlanePhaseMeasure.rational (u : Dual ℚ D) (f : W) :
    Δ ((n₀ u) f).val = Δ f.val := by
  have he : ((n₀ u) f).val = planeLevelMultiplier θ c b (planeRationalCharacter θ b u) f.val := by
    funext x
    rw [planeLevelMultiplier,planeRationalCharacter_apply θ c hc b]
    rfl
  have hg := ((n₀ u) f).property
  rw [he] at hg ⊢
  rw [hρ.multiplier e θ c μ hc hu b hd hθ _ f.property hg,planeRationalCharacter_zero,mul_one]

include hc hu hd hθ hρ hξ in
theorem IsPlanePhaseMeasure.generators (s : J) (hs : s ∈ frameLeviGenerators w₀ n₀ l₀) (f : W) :
    Δ (s f).val = Δ f.val := by
  rcases hs with (rfl | ⟨u,rfl⟩) | ⟨t,rfl⟩
  · exact hρ.fourier e θ c μ hc hu hξ f.property
  · exact hρ.rational e θ c μ hc hu b hd hθ u f
  · exact hρ.levi e θ c μ hc hu hξ t⁻¹ f.property (f.property.levi t⁻¹)

variable (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew) (dy : Measure (ℝ ⊗[ℚ] D)ˣ)
    (ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (m : rationalLevels θ → ℝ) (a : ℝ) [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

include hc hu hd hθ hρ hξ b in
/-- A phase measure with constant weight and the theta measure with variable
weights have the same weight at each nonzero locally finite orbital measure. -/
theorem IsPlanePhaseMeasure.mass_eq
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c (FiniteAdeles ℚ) x = finiteLevel θ i)
    (hm : ∀ i, 0 ≤ m i) (ha : 0 ≤ a)
    (hbox : HasPlaneBoxMeasures θ c dx dw dy ν m (ξ))
    (hbox' : HasPlaneBoxMeasures θ c dx dw dy ν (fun _ => a) ρ)
    (i : rationalLevels θ) (hi : ν i ≠ 0) [IsFiniteMeasureOnCompacts (ν i)] : m i = a := by
  obtain ⟨x,hx⟩ := Measure.nonempty_support hi
  obtain ⟨U,hU,ho,hxU⟩ := exists_compact_open_plane_subgroup (isCompact_singleton (x := x))
  obtain ⟨S,hS,hred⟩ := exists_planeWignerCover e θ c hc hu b hθ hd
  let C := planeWignerBlock e θ c S
  let := blockTopology C
  let f : SchwartzMap X ℂ → W := fun φ => ⟨compactOpenPlaneTest U φ,
    isPlaneWignerTest_of_schwartzBruhat e θ c hc hu _
      (Submodule.subset_span (isPureSchwartzBruhat_compactOpenPlaneTest e U hU ho φ))⟩
  refine mass_eq_of_planeReduction θ c dx dw dy ν m a (ξ) ρ hθ hc hν hbox hbox' U hU ho hm ha
    (frameLeviGenerators w₀ n₀ l₀) C (blockTopology_compact C) τ B₀ hred
    (fun φ g => (g (f φ)).val) (fun φ => hS.plane_local_bound e θ c hc hu (f φ)) ?_ ?_ ?_
    i ⟨x,hxU rfl,hx⟩ hU.measure_lt_top.ne
  · intro φ t ht u
    unfold planeWignerAction planeWignerScale
    rw [dite_eq_left ht]
    exact adelicPlaneModulation_box θ c u U t φ
  · intro φ s hs k _
    refine ⟨1,norm_one,?_⟩
    unfold planeWignerScale
    rw [dite_eq_left (zero_lt_one.trans_le hs),one_smul]
    rfl
  · intro φ s hs g
    exact congrArg norm (hρ.generators e θ c μ hc hu b hd hθ hξ s hs (g (f φ)))

end Langlands.Global.WeilSiegel
