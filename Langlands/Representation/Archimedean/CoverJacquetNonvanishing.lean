import Langlands.Representation.Archimedean.CoverJacquetRadialBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-! # Minimal Jacquet nonvanishing for finite central covers -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Algebra.UniversalEnveloping Langlands.Archimedean
  Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

private theorem eq_zero_of_backwardGronwall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f f' : ℝ → X} {s₀ K A : ℝ}
    (hderiv : ∀ s, HasDerivAt f (f' s) s)
    (hbound : ∀ s ≥ s₀, ‖f' s‖ ≤ K * ‖f s‖)
    (hdecay : ∀ s ≥ s₀, ‖f s‖ ≤ A * Real.exp (-(K + 1) * s)) :
    f s₀ = 0 := by
  have hgron (T : ℝ) (hT : s₀ ≤ T) : ‖f s₀‖ ≤ ‖f T‖ * Real.exp (K * (T - s₀)) := by
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hderiv s).continuousAt
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun u => f (s₀ + T - u)) (f' := fun u => -f' (s₀ + T - u))
      (δ := ‖f T‖) (K := K) (ε := 0) (a := s₀) (b := T)
      (hc.comp (continuous_const.sub continuous_id)).continuousOn
      (fun u _ => (HasDerivAt.comp_const_sub (s₀ + T) u (hderiv _)).hasDerivWithinAt)
      (by simp) (fun u hu => by
        rw [norm_neg, add_zero]
        exact hbound _ (by linarith [hu.2]))
      T ⟨hT, le_rfl⟩
    simpa [gronwallBound_ε0] using h
  have hfinal (T : ℝ) (hT : s₀ ≤ T) :
      ‖f s₀‖ ≤ (A * Real.exp (-(K * s₀))) * Real.exp (-T) := by
    calc
      _ ≤ ‖f T‖ * Real.exp (K * (T - s₀)) := hgron T hT
      _ ≤ (A * Real.exp (-(K + 1) * T)) * Real.exp (K * (T - s₀)) :=
        mul_le_mul_of_nonneg_right (hdecay T hT) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hlim : Filter.Tendsto (fun T => (A * Real.exp (-(K * s₀))) * Real.exp (-T))
      Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (A * Real.exp (-(K * s₀)))
  exact norm_le_zero_iff.mp
    (ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨s₀, hfinal⟩))

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (hp : IsFiniteCentralCover p)
  (π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p))

local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ D
local notation "F" => R.coverCompactFiniteFiltration p hp π

/-- The coinvariants of the covered compact-finite smooth module under the
complex nilradical action. -/
abbrev coverJacquetModule (P : ParabolicPair R) :=
  V ⧸ P.nilradicalActionSpan D

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure]

set_option maxHeartbeats 500000 in
include ν μ in
/-- The compact-finite smooth vectors of the covered Hilbert module are dense. -/
theorem denseRange_coverCompactFiniteInclusion : DenseRange j := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace G := R.locallyCompactSpace
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space E := hp.t2Space
  let : SecondCountableTopology E := hp.secondCountableTopology
  let : CompactSpace (R.coverMaximalCompact p) :=
    isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  have hd : Dense {v | FiniteVectors.IsFiniteVector π.restrictToCompact v} :=
    dense_finiteVectors_of_compactUnitary ν (π.action.comp (R.coverMaximalCompact p).subtype)
      (π.continuous_action.comp (continuous_subtype_val.prodMap continuous_id))
      (fun k => π.unitary k)
  refine hd.mono fun v hv => ?_
  exact ⟨⟨⟨v, π.isSmoothVector_of_compactFinite 𝓘(ℝ, R.lieAlgebra) ν μ hv⟩, hv⟩, rfl⟩

omit [MeasurableSpace E] [BorelSpace E] in
set_option maxHeartbeats 900000 in
private theorem coverJacquetCoefficient_eq_zero_of_full
    (P : ParabolicPair R) (hfull : P.nilradicalActionSpan D = ⊤)
    (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (hW : ∀ X ∈ R.kAlgebra, ∀ w ∈ W, D X w ∈ W)
    (d : ℕ) (hrec : ∀ m, d ≤ m → F W (m + 1) ≤ F W m ⊔
      Submodule.span ℂ {w | ∃ Y ∈ P.complexNilradical, ∃ v ∈ F W m, w = D Y v})
    (u : V) (hu : u ∈ W) :
    R.coverJacquetCoefficient p hp π P 0 u u = 0 := by
  classical
  let M := R.coverJacquetCoefficient p hp π P
  have hΦderiv (v w : V) (s : ℝ) :
      HasDerivAt (fun t => M t v w) (M s v (D (1 ⊗ₜ[ℝ] (-P.regularLie)) w)) s :=
    R.hasDerivAt_coverMatrixCoefficient p hp π (-P.regularLie) v w s
  let : FiniteDimensional ℂ (F W d) :=
    inferInstanceAs (FiniteDimensional ℂ (moduleFiltration R.complexLieAlgebra ρ W d))
  let : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  let : Module.Free ℂ (F W d) := Module.Free.of_divisionRing ℂ (F W d)
  let ι := Fin (Module.finrank ℂ W)
  let κ := Fin (Module.finrank ℂ (F W d))
  let b := Module.finBasis ℂ W
  let c := Module.finBasis ℂ (F W d)
  let Φ (s : ℝ) (i : ι) (k : κ) := M s (b i).val (c k).val
  let X := (1 : ℂ) ⊗ₜ[ℝ] (-P.regularLie)
  let Φ' (s : ℝ) (i : ι) (k : κ) := M s (b i).val (D X (c k).val)
  have hderiv (s : ℝ) : HasDerivAt Φ (Φ' s) s :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun k => hΦderiv _ _ s
  have hmem (k : κ) : D X (c k).val ∈ F W (d + 1) := by
    have hX : UniversalEnvelopingAlgebra.ι ℂ X ∈ degreeFiltration ℂ R.complexLieAlgebra 1 := by
      rw [degreeFiltration_one]
      exact generator_mem_degreeOne ℂ R.complexLieAlgebra X
    have ha := action_moduleFiltration_le ρ W hX (c k).property
    simpa only [UniversalEnvelopingAlgebra.lift_ι_apply, Nat.add_comm 1 d,
      Submodule.mem_comap, coverCompactFiniteFiltration] using ha
  have hpos (s₀ : ℝ) (hs₀ : 0 < s₀) : M s₀ u u = 0 := by
    have hbd (v w : V) (hv : v ∈ W) (hw : ∃ m, w ∈ F W m) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≥ s₀, ‖M s v w‖ ≤ C * ∑ i, ∑ k, ‖Φ s i k‖ :=
      R.coverJacquetCoefficient_bound_of_filtration p hp π P W W hW hW d hrec b c hs₀ v hv w hw
    choose C hC0 hC using fun (i : ι) (k : κ) =>
      hbd (b i).val (D X (c k).val) (b i).property ⟨d + 1, hmem k⟩
    let B : ℝ := ∑ i, ∑ k, C i k
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hC0 _ _
    have hCB (i : ι) (k : κ) : C i k ≤ B :=
      (Finset.single_le_sum (f := C i) (fun k _ => hC0 i k) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun i => ∑ k, C i k)
          (fun i _ => Finset.sum_nonneg fun k _ => hC0 i k) (Finset.mem_univ i))
    let size : ℝ := (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)
    let K := B * size
    have hsum (s : ℝ) : ∑ i, ∑ k, ‖Φ s i k‖ ≤ size * ‖Φ s‖ := by
      calc
        _ ≤ ∑ _i : ι, ∑ _k : κ, ‖Φ s‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
            (norm_le_pi_norm (Φ s i) k).trans (norm_le_pi_norm (Φ s) i)
        _ = _ := by simp [size, mul_assoc]
    have hbound (s : ℝ) (hs : s₀ ≤ s) : ‖Φ' s‖ ≤ K * ‖Φ s‖ := by
      refine (pi_norm_le_iff_of_nonneg (by dsimp [K, size]; positivity)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (by dsimp [K, size]; positivity)).mpr fun k => ?_
      calc
        _ ≤ C i k * ∑ i, ∑ k, ‖Φ s i k‖ := hC i k s hs
        _ ≤ B * (size * ‖Φ s‖) := mul_le_mul (hCB i k) (hsum s)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hB0
        _ = K * ‖Φ s‖ := (mul_assoc _ _ _).symm
    choose A hA0 hA using fun (i : ι) (k : κ) =>
      R.coverJacquetCoefficient_rapid_decay p hp π P hfull (b i).val (c k).val (K + 1)
    let total : ℝ := ∑ i, ∑ k, A i k
    have htotal : 0 ≤ total := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hA0 _ _
    have hdecay (s : ℝ) (hs : s₀ ≤ s) : ‖Φ s‖ ≤ total * Real.exp (-(K + 1) * s) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
      refine (hA i k s (hs₀.le.trans hs)).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact (Finset.single_le_sum (f := A i) (fun k _ => hA0 i k) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun i => ∑ k, A i k)
          (fun i _ => Finset.sum_nonneg fun k _ => hA0 i k) (Finset.mem_univ i))
    have hz := eq_zero_of_backwardGronwall hderiv hbound hdecay
    have huF : u ∈ F W 0 := by
      change u ∈ moduleFiltration R.complexLieAlgebra ρ W 0
      rwa [moduleFiltration_zero]
    obtain ⟨c₀, _, hc₀⟩ := hbd u u hu ⟨0, huF⟩
    exact norm_le_zero_iff.mp (by simpa only [hz, Pi.zero_apply, norm_zero,
      Finset.sum_const_zero, mul_zero] using hc₀ s₀ le_rfl)
  have hc : Continuous (fun s => M s u u) :=
    continuous_iff_continuousAt.mpr fun s => (hΦderiv u u s).continuousAt
  have hclosed : IsClosed {s | M s u u = 0} := isClosed_eq hc continuous_const
  exact closure_minimal (s := Ioi (0 : ℝ)) (fun s hs => hpos s hs) hclosed
    (closure_Ioi (0 : ℝ) ▸ self_mem_Ici)

set_option maxHeartbeats 800000 in
include ν μ in
/-- Minimal nilradical coinvariants of a covered irreducible unitary Hilbert
representation of an inner-type group are nonzero. -/
theorem coverJacquetModule_nontrivial (hR : R.IsInnerType) (P : ParabolicPair R) (hP : P.IsMinimal) :
    Nontrivial (R.coverJacquetModule p hp π P) := by
  classical
  apply Submodule.Quotient.nontrivial_iff.mpr
  intro hfull
  obtain ⟨W, hWfin, hZ, hW, hgen⟩ := R.coverCompactFinite_exists_stableGenerators p hp π ν μ hR P hP
  let : FiniteDimensional ℂ W := hWfin
  have hZ' : ∀ z ∈ R.envelopingCenter, ∀ w ∈ W, ρ z w ∈ W := by
    rw [R.lift_coverCompactFiniteLieAction p hp π]
    exact hZ
  obtain ⟨d, hd⟩ := P.exists_moduleFiltration_succ_le_of_stable_submodule hP D W hZ' hW
  have hWbot : W = ⊥ := by
    apply (Submodule.eq_bot_iff W).mpr
    intro u hu
    have hz := coverJacquetCoefficient_eq_zero_of_full R p hp π P hfull W hW d hd u hu
    rw [coverJacquetCoefficient, zero_smul, R.coverExp_zero p hp, R.coverMatrixCoefficient_apply,
      map_one, one_apply_eq_self, inner_self_eq_zero] at hz
    exact (Subtype.val_injective.comp Subtype.val_injective) (hz.trans (map_zero j).symm)
  let : Module (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) V :=
    Module.compHom V (R.coverCompactFiniteEnvelopingAction p hp π).toRingHom
  change Submodule.span (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (W : Set V) = ⊤ at hgen
  simp only [hWbot, Submodule.bot_coe, Submodule.span_zero_singleton] at hgen
  let : Nontrivial π.Space := π.irreducible.1
  obtain ⟨v, hv⟩ := exists_ne (0 : π.Space)
  have hsub : range j ⊆ ({0} : Set π.Space) := by
    rintro _ ⟨u, rfl⟩
    have hu : u ∈ (⊥ : Submodule (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) V) :=
      hgen.symm ▸ Submodule.mem_top
    simp [(Submodule.mem_bot _).mp hu]
  exact hv (closure_minimal hsub isClosed_singleton
    (R.denseRange_coverCompactFiniteInclusion p hp π ν μ v))

end Langlands.RealReductive.RealReductiveGroup
