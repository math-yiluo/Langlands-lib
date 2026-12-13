import Langlands.BaseChange.CyclicSphericalRowVanishing

/-! # Spherical tensor traces of the normalized Jacquet modules -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.CyclicSpherical

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData Unramified BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace CyclicSteinbergRectangularParameters
open Correspondence JacquetLanglands RankinSelberg RotationCosetTables TwistedVanDijk
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "K" => F.Carrier

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

set_option hygiene false in
local notation "ζ" => Circle.toUnits (κ ϖ)

open CyclicJacquetTableRefinement

variable {π : 𝒪[K]} (hπ : Irreducible π) {m r d k : ℕ} (h : m + 1 = r * (d + 1))
  (hr : 0 < r) (κ : Kˣ →* Circle) {s : Fin k → ℕ} (hs : ∑ i, (s i + 1) = m + 1)

set_option hygiene false in
local notation "B" => succBlockShape s hs

set_option hygiene false in
local notation "ρ" => inducedSteinberg.{u,v} F h ζ

set_option hygiene false in
local notation "J" C => (T).normalizedJacquet C ρ

set_option hygiene false in
local notation "D" C => kappaNormalizedJacquetEnd C hA

set_option hygiene false in
local notation "L" => (rotationParahoric hπ (columnShape h hr)).toSubgroup


open Classical in
private theorem cutTensor (f : ∀ i, SphericalHeckeAlgebra F (s i)) (a : Fin k → ℤ)
    (hf : ∀ i x, matrixDeterminantOrder F (s i) x ≠ a i → f i x = 0) :
    SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet (F := K) B)
      (SchwartzBruhat.piTensor fun i => (f i).val) =
        if a ∈ compactJacquetObtuseOrders B then SchwartzBruhat.piTensor fun i => (f i).val
        else 0 := by
  apply Hecke.TestFunction.ext
  intro x
  erw [SchwartzBruhat.cutoff_apply]
  by_cases hx : ∀ i, matrixDeterminantOrder F (s i) (x i) = a i
  · have hm : x ∈ compactJacquetObtuseSet (F := K) B ↔ a ∈ compactJacquetObtuseOrders B := by
      change (fun i => matrixDeterminantOrder F (s i) (x i)) ∈ compactJacquetObtuseOrders B ↔ _
      rw [funext hx]
    by_cases ha : a ∈ compactJacquetObtuseOrders B
    · rw [ite_eq_left ha, Set.indicator_of_mem (hm.mpr ha)]
    · rw [ite_eq_right ha, Set.indicator_of_notMem (mt hm.mp ha)]; rfl
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    have hz : SchwartzBruhat.piTensor (fun i => (f i).val) x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hf i _ hi)
    rw [Set.indicator_apply]
    split <;> split <;> first | exact hz | exact hz.symm | rfl

private theorem tensor_invariant (hdiv : ∀ i, r ∣ (B).size i)
    (f : ∀ i, SphericalHeckeAlgebra F (s i)) :
    SchwartzBruhat.piTensor (fun i => (f i).val) ∈
      TestFunction.biInvariant ((L).comap ((B).leviEmbedding K)) ((L).comap ((B).leviEmbedding K)) := by
  have hk (g : (L).comap ((B).leviEmbedding K)) (i : Fin k) :
      g.val i ∈ sphericalOpenSubgroup F (s i) :=
    J0_le_Kint _ ((leviEmbedding_mem_columnParahoric_iff h hr B hdiv g.val).mp g.property i)
  constructor
  · intro g x
    exact Finset.prod_congr (rfl : (Finset.univ : Finset (Fin k)) = _) fun i _ => (f i).property.1 ⟨_, hk g i⟩ (x i)
  · intro g x
    exact Finset.prod_congr (rfl : (Finset.univ : Finset (Fin k)) = _) fun i _ => (f i).property.2 ⟨_, hk g i⟩ (x i)

variable [MeasurableSpace K] [BorelSpace K] (μF : Measure K) [μF.IsAddHaarMeasure]
  (A : Module.End ℂ _) (hA : IsKappaIntertwiner κ ρ A) (hρ : IsAdmissible ρ)

local instance jacquetHaar : (orbitalDescentLeviHaar K B).IsHaarMeasure :=
  orbitalDescentLeviHaar_isHaarMeasure K B

open Classical in
set_option maxHeartbeats 8500000 in
include hρ in
theorem jacquetTensor
    (hμF : μF.real (𝒪[K] : Set K) = 1)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K))
    (hfix : ∀ x ∈ fixedVectors ρ L, A x = x)
    (hJ : IsAdmissible (J B))
    (hfin : IsFiniteLength (_root_.MonoidAlgebra ℂ ((B).Levi K)) (J B).asModule)
    (f : ∀ i, SphericalHeckeAlgebra F (s i)) (a : Fin k → ℤ)
    (hf : ∀ i x, matrixDeterminantOrder F (s i) x ≠ a i → f i x = 0) :
    twistedDistribution (orbitalDescentLeviHaar K B) (J B) hJ (D B)
      (SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet B)
        (SchwartzBruhat.piTensor fun i => (f i).val)) =
      if a ∈ compactJacquetObtuseOrders B ∧ (∀ i, s i + 1 = r) then
        ∏ i, (((((T).residueCardinality : ℝ) ^ (-a i)) ^
          (balancedTargetExponent (C := B) (d + 1) r i) : ℝ) : ℂ) * rowEval F (s i) (f i)
      else 0 := by
  rw [cutTensor F hs f a hf]
  by_cases ha : a ∈ compactJacquetObtuseOrders B
  swap
  · rw [ite_eq_right ha, map_zero, ite_eq_right (fun h => ha h.1)]
  simp only [ha, true_and, ite_true]
  have ho : (T).ord (ϖ : K) = 1 := ord_coe_of_irreducible F hπ
  have red := cyclicJacquetTraceReduction.{u,v} F h B ϖ κ hr (orbitalDescentLeviHaar K B)
    A hA hJ ho hker hfin
  by_cases hdiv : ∀ i, r ∣ (B).size i
  · obtain ⟨S, ⟨e⟩, hS, hSadm, htr⟩ := red.2 hdiv
    let P := balancedTargetBlock.{u,v} hdiv F (d + 1) hr ζ
    have hrow (i : Fin k) := shiftedRow.{u,v} F hπ (m := s i) (balancedTargetRank_eq hdiv i)
      (balancedTargetRank_pos hdiv i) hr κ μF hμF hker (balancedTargetExponent (C := B) (d + 1) r i)
    choose hadm hval using hrow
    have hP : IsAdmissible (FiniteTensor.external P) := FiniteTensor.isAdmissible_external P hadm
    have hV : ∀ y ∈ fixedVectors S.toRepresentation ((L).comap ((B).leviEmbedding K)),
        (D B).restrict hS y = y := by
      intro y hy
      exact Subtype.ext (cyclicJacquetColumnFixed hπ h hr B hA hdiv hρ hfix y.val
        (fun g => congrArg Subtype.val (hy g)))
    let μ := orbitalDescentLeviHaar K B
    let : μ.IsHaarMeasure := orbitalDescentLeviHaar_isHaarMeasure K B
    rw [htr]
    refine (CyclicSteinbergColumnTestAction.twistedDistribution_eq_of_fixed μ _ hSadm _ hV _
      (tensor_invariant F hπ h hr hs hdiv f)).trans ?_
    rw [Character.distribution_eq_of_equiv μ hSadm hP e]
    let μi := fun i : Fin k => sphericalHaar F (s i)
    have he : μ = Measure.pi μi := orbitalDescentLeviHaar_eq_pi_sphericalHaar F hs
    have ht := InducedRotationCosetTrace.distribution_external_piTensor_of_mass
      (H := fun i : Fin k => GeneralLinear (s i + 1) K)
      (fun i => (standardMaximalCompact K (s i + 1) : Set _)) μ μi
      (by rw [he, Measure.pi_pi]; simp [μi, spherical_mass])
      (fun i => spherical_mass F (s i)) P hadm (fun i => (f i).val)
    refine ht.trans ?_
    by_cases hall : ∀ i, s i + 1 = r
    · rw [ite_eq_left hall]
      exact Finset.prod_congr rfl fun i _ => (hval i (f i) (a i) (hf i)).trans (ite_eq_left (hall i))
    · rw [ite_eq_right hall]
      obtain ⟨i, hi⟩ := not_forall.mp hall
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hval i (f i) (a i) (hf i)).trans (ite_eq_right hi))
  · have hno : ¬ ∀ i, s i + 1 = r := fun hv => hdiv fun i => dvd_of_eq (hv i).symm
    rw [red.1 hdiv, LinearMap.zero_apply, ite_eq_right hno]

end Langlands.BaseChange.CyclicSpherical
