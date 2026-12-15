import Langlands.Covering.KazhdanPatterson.KPPrincipalTraceBound
import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableGeneric

/-! # Finiteness from product comparisons on principal indicators -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory ValuativeRel BaseChange JacquetLanglands Conductor Filter Set PrincipalLayer
open HarmonicAnalysis
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology
attribute [local instance] trivialCoefficientAction

theorem kpFinite_dimension_support {ι : Type} {d : ι → ℕ}
    (hs : Summable fun i => (d i : ℂ)) : {i | d i ≠ 0}.Finite := by
  have h : ∀ᶠ i in cofinite, ‖(d i : ℂ)‖ < 1 :=
    hs.tendsto_cofinite_zero.norm.eventually (gt_mem_nhds (by simp))
  apply Set.Finite.subset (show {i | ‖(d i : ℂ)‖ < 1}ᶜ.Finite from h)
  intro i hi
  change d i ≠ 0 at hi
  change ¬ ‖(d i : ℂ)‖ < 1
  rw [Complex.norm_natCast, not_lt]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi

/-- Cancel the common volumes in a summable product comparison. -/
theorem kpTraceProductGrowth {T ι : Type} [Fintype T] (X : T → Type)
    (L : ∀ v, X v → ℂ) (R : ∀ v, ι → X v → ℂ) (d : T → ι → ℕ → ℕ) (B : T → ℕ → ℕ)
    (A : ℂ) (hcomp : ∀ x : ∀ v, X v, HasSum (fun i => ∏ v, R v i (x v)) (A * ∏ v, L v (x v)))
    (hloc : ∀ v, ∃ C : ℝ, ∀ᶠ m in atTop, ∃ (x : X v) (u : ℝ), 0 < u ∧
      (∀ i, R v i x = u * (d v i m : ℂ)) ∧ ‖L v x‖ ≤ u * (C * B v m)) :
    ∃ C : ℝ, ∀ᶠ m in atTop,
      let D := fun i => ∏ v, d v i m
      {i | D i ≠ 0}.Finite ∧ (Summable fun i => (D i : ℂ)) ∧
        ‖∑' i, (D i : ℂ)‖ ≤ C * (↑(∏ v, B v m) : ℝ) := by
  choose C hC using hloc
  refine ⟨‖A‖ * ∏ v, C v, ?_⟩
  filter_upwards [eventually_all.mpr hC] with m hm D
  choose x u hu he hb using hm
  let U := ∏ v, u v
  have hU : 0 < U := Finset.prod_pos fun v _ => hu v
  have hs := hcomp x
  have hsum : HasSum (fun i => (U : ℂ) * (D i : ℂ)) (A * ∏ v, L v (x v)) := by
    simpa only [he, Finset.prod_mul_distrib, U, D, Complex.ofReal_prod, Nat.cast_prod] using hs
  have hs' : Summable fun i => (D i : ℂ) := by
    have hn := Complex.ofReal_ne_zero.mpr hU.ne'
    simpa only [inv_mul_cancel_left₀ hn] using hsum.summable.mul_left (U : ℂ)⁻¹
  refine ⟨kpFinite_dimension_support hs', hs', ?_⟩
  apply le_of_mul_le_mul_left _ hU
  have hmul := (hs'.hasSum.mul_left (U : ℂ)).unique hsum
  calc
    U * ‖∑' i, (D i : ℂ)‖ = ‖(U : ℂ) * ∑' i, (D i : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hU.le]
    _ = ‖A‖ * ∏ v, ‖L v (x v)‖ := by rw [hmul, norm_mul, norm_prod]
    _ ≤ ‖A‖ * ∏ v, u v * (C v * B v m) := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => hb v)) (norm_nonneg A)
    _ = _ := by simp only [Finset.prod_mul_distrib, Nat.cast_prod, U]; ring

set_option maxHeartbeats 1600000 in
def KPPrincipalTraceFamilyStatement : Prop :=
  ∀ (T : Type) [Fintype T] (F : T → Type) [∀ v, Field (F v)] [∀ v, ValuativeRel (F v)]
    [∀ v, TopologicalSpace (F v)] [∀ v, IsNonarchimedeanLocalField (F v)] [∀ v, CharZero (F v)]
    (r n : ℕ) [NeZero n] [∀ v, Fintype (rootsOfUnity n (F v))]
    (hn : ∀ v, (n : F v) ≠ 0) (hζ : ∀ v, (primitiveRoots n (F v)).Nonempty)
    (κ : ∀ v, CentralTwoCocycle (GeneralLinear (r+1) (F v)) (rootsOfUnity n (F v)))
    (H : ∀ v, (F v)ˣ →* (F v)ˣ →* rootsOfUnity n (F v)) (c : ℤ),
    (∀ v, H v = KTheory.hilbertNormResiduePairing (hζ v) ∨
      H v = (KTheory.hilbertNormResiduePairing (hζ v))⁻¹) →
    let σ := fun v => (κ v).pointwiseMul (determinantTwist (H v) c)
    (∀ v (t u : Fin (r+1) → (F v)ˣ), σ v (diagonalUnits t, diagonalUnits u) =
      torusPairing (H v) c t u) →
    ∀ D : ∀ v, LocalSplitData (projection (σ v)),
    letI : ∀ v, TopologicalSpace (σ v).Extension := fun v => (D v).topology
    letI : ∀ v, IsTopologicalGroup (σ v).Extension := fun v => (D v).isTopologicalGroup
    letI : ∀ v, T2Space (GeneralLinear (r+1) (F v)) := fun v =>
      LocalFieldTopology.generalLinear_t2Space (F v) (r+1)
    letI : ∀ v, LocallyCompactSpace (GeneralLinear (r+1) (F v)) := fun v =>
      LocalFieldTopology.generalLinear_locallyCompactSpace (F v) (r+1)
    letI : ∀ v, TotallyDisconnectedSpace (GeneralLinear (r+1) (F v)) := fun v =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace (F v) (r+1)
    letI : ∀ v, T2Space (σ v).Extension := fun v => (D v).t2Space
    letI : ∀ v, LocallyCompactSpace (σ v).Extension := fun v => (D v).locallyCompactSpace
    letI : ∀ v, TotallyDisconnectedSpace (σ v).Extension := fun v => (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (σ v).Extension := fun _ => borel _
    letI : ∀ v, BorelSpace (σ v).Extension := fun _ => ⟨rfl⟩
    letI : ∀ v, MeasurableSpace (GeneralLinear (r+1) (F v)) := fun _ => borel _
    letI : ∀ v, BorelSpace (GeneralLinear (r+1) (F v)) := fun _ => ⟨rfl⟩
    ∀ [∀ v, MeasurableSpace (F v)ˣ] [∀ v, BorelSpace (F v)ˣ]
      [∀ v, MeasurableSpace (Subgroup.center (σ v).Extension)]
      [∀ v, BorelSpace (Subgroup.center (σ v).Extension)]
      (μZ : ∀ v, Measure (F v)ˣ) [∀ v, (μZ v).IsHaarMeasure],
    ∃ νZ : ∀ v, Measure (Subgroup.center (σ v).Extension), (∀ v, (νZ v).IsHaarMeasure) ∧
    ∀ (ε : ∀ v, FaithfulCoefficientCharacter (rootsOfUnity n (F v)))
      (μ : ∀ v, Measure (GeneralLinear (r+1) (F v))) [∀ v, (μ v).IsHaarMeasure]
      (ν : ∀ v, Measure (σ v).Extension) [∀ v, (ν v).IsHaarMeasure]
      (V : T → Type) [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
      (π : ∀ v, Representation ℂ (GeneralLinear (r+1) (F v)) (V v))
      (hπ : ∀ v, IsSquareIntegrable (π v)), (∀ v, (π v).IsIrreducible) →
    ∀ (ι : Type) (W : ι → T → Type) [∀ i v, AddCommGroup (W i v)] [∀ i v, Module ℂ (W i v)]
      (ρ : ∀ i v, Representation ℂ (σ v).Extension (W i v)) (hρ : ∀ i v, IsAdmissible (ρ i v))
      (A : ℂ),
    (∀ (f : ∀ v, SchwartzBruhat (GeneralLinear (r+1) (F v))) (ft : ∀ v, SchwartzBruhat (σ v).Extension),
      (∀ v (ω : (F v)ˣ →* ℂˣ), IsOpen (ω.ker : Set (F v)ˣ) →
        AreKPCentralAverageMatching (hn v) (κ v) (H v) c (ε v) (μZ v) (νZ v) ω (f v) (ft v)) →
      HasSum (fun i => ∏ v, Character.distribution (ν v) (ρ i v) (hρ i v) (ft v))
        (A * ∏ v, Character.distribution (μ v) (π v) (hπ v).isAdmissible (f v))) →
    ∀ (S : ∀ v, OpenSubgroup (σ v).Extension), (∀ v, IsCompact (S v : Set (σ v).Extension) ∧
      Set.InjOn (projection (σ v)) (S v : Set (σ v).Extension)) →
    let d := fun i m => ∏ v, Module.finrank ℂ
      (fixedVectors (ρ i v) (upstairs (projection (σ v)) (S v) (m * 2)))
    (∃ C : ℝ, ∀ᶠ m in atTop, {i | d i m ≠ 0}.Finite ∧ (Summable fun i => (d i m : ℂ)) ∧
      ‖∑' i, (d i m : ℂ)‖ ≤ C * (↑(∏ v, (Nat.card 𝓀[F v]) ^ (m*((r+1)*r))) : ℝ)) ∧
    let Q := fun v => (σ v).Extension ⧸ Subgroup.center (σ v).Extension
    letI : ∀ v, MeasurableSpace (Q v) := fun v => borel (Q v)
    letI : ∀ v, BorelSpace (Q v) := fun _ => ⟨rfl⟩
    ∀ (η : ∀ v, Measure (Q v)) [∀ v, (η v).IsHaarMeasure],
      (∀ i v, (ρ i v).IsIrreducible ∧ IsSquareIntegrableModCenter (ρ i v) (η v)) → Finite ι

set_option maxHeartbeats 3000000 in
theorem kpPrincipalTraceFamily : KPPrincipalTraceFamilyStatement := by
  intro T _ F _ _ _ _ _ r n _ _ hn hζ κ H c hH σ hτ D
  let : ∀ v, TopologicalSpace (σ v).Extension := fun v => (D v).topology
  let : ∀ v, IsTopologicalGroup (σ v).Extension := fun v => (D v).isTopologicalGroup
  let : ∀ v, T2Space (GeneralLinear (r+1) (F v)) := fun v =>
    LocalFieldTopology.generalLinear_t2Space (F v) (r+1)
  let : ∀ v, LocallyCompactSpace (GeneralLinear (r+1) (F v)) := fun v =>
    LocalFieldTopology.generalLinear_locallyCompactSpace (F v) (r+1)
  let : ∀ v, TotallyDisconnectedSpace (GeneralLinear (r+1) (F v)) := fun v =>
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (F v) (r+1)
  let : ∀ v, T2Space (σ v).Extension := fun v => (D v).t2Space
  let : ∀ v, LocallyCompactSpace (σ v).Extension := fun v => (D v).locallyCompactSpace
  let : ∀ v, TotallyDisconnectedSpace (σ v).Extension := fun v => (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (σ v).Extension := fun _ => borel _
  let : ∀ v, BorelSpace (σ v).Extension := fun _ => ⟨rfl⟩
  let : ∀ v, MeasurableSpace (GeneralLinear (r+1) (F v)) := fun _ => borel _
  let : ∀ v, BorelSpace (GeneralLinear (r+1) (F v)) := fun _ => ⟨rfl⟩
  intro _ _ _ _ μZ _
  choose νZ hνZ ht using fun v => kpPrincipalTraceBound (hn v) (hζ v) (κ v) (H v) c
    (hH v) (hτ v) (D v) (μZ v)
  refine ⟨νZ,hνZ,?_⟩
  intro ε μ _ ν _ V _ _ π hπ hi ι W _ _ ρ hρ A hcomp S hS d
  let X := fun v => {x : SchwartzBruhat (GeneralLinear (r+1) (F v)) × SchwartzBruhat (σ v).Extension //
    ∀ ω : (F v)ˣ →* ℂˣ, IsOpen (ω.ker : Set (F v)ˣ) →
      AreKPCentralAverageMatching (hn v) (κ v) (H v) c (ε v) (μZ v) (νZ v) ω x.1 x.2}
  let L := fun v (x : X v) => Character.distribution (μ v) (π v) (hπ v).isAdmissible x.val.1
  let R := fun v i (x : X v) => Character.distribution (ν v) (ρ i v) (hρ i v) x.val.2
  let b := fun v i (m : ℕ) => Module.finrank ℂ
    (fixedVectors (ρ i v) (upstairs (projection (σ v)) (S v) (m * 2)))
  let B := fun v (m : ℕ) => (Nat.card 𝓀[F v]) ^ (m*((r+1)*r))
  obtain ⟨C,hC⟩ := kpTraceProductGrowth X L R b B A
    (fun x => hcomp (fun v => (x v).val.1) (fun v => (x v).val.2) (fun v => (x v).property))
    (fun v => by
      obtain ⟨M,_,hm⟩ := ht v (ε v) (μ v) (ν v) (π v) (hπ v) (hi v)
      refine ⟨M,?_⟩
      filter_upwards [hm (S v) (hS v).1 (hS v).2] with m hm'
      obtain ⟨f,ft,hmatch,_,hp,he,hu⟩ := hm'
      refine ⟨⟨(f,ft),hmatch⟩,_,hp,fun i => he (ρ i v) (hρ i v),?_⟩
      simpa only [B,Nat.cast_pow] using hu)
  refine ⟨⟨C,hC⟩,?_⟩
  intro Q η _ hs
  exact kpSquareIntegrableFamilyFinite T F r n σ D hn η S hS ι W ρ hs C
    (hC.mono fun _ h => h.2).frequently

#check KPPrincipalTraceFamilyStatement
end Langlands.KazhdanPatterson
