import Langlands.Stabilization.Ordinary.HeightTransport

/-! # Convergence on products of regular orbital quotients -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
open Filter Topology MeasureTheory
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy
open Langlands.Stabilization.Geometric Langlands.QuotientIntegration
open Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical ENNReal CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.HeightRows.Slice

section Product

variable {I : Type} [Fintype I] {X : I → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Y : I → Type} [∀ i, MeasurableSpace (Y i)]

/-- The support condition is tested one coordinate at a time, even for a joint test. -/
theorem tendsto_product (μ₀ : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (μ₀ i)]
    (f : (∀ i, X i) → ℂ) (hf : Continuous f)
    (a : ∀ i, ℕ → Y i → X i) (b : ∀ i, Y i → X i)
    (ha : ∀ i n, Measurable (a i n))
    (ht : ∀ i y, Tendsto (fun n => a i n y) atTop (𝓝 (b i y)))
    (hb : ∀ i, ∃ (E : Set (X i)) (D : Set (Y i)),
      IsCompact E ∧ MeasurableSet D ∧ μ₀ i D < ∞ ∧ ∀ᶠ n in atTop,
        ∀ y : (∀ i, Y i), f (fun i => a i n (y i)) ≠ 0 → a i n (y i) ∈ E ∧ y i ∈ D) :
    Tendsto (fun n => ∫ y, f (fun i => a i n (y i)) ∂Measure.pi μ₀) atTop
      (𝓝 (∫ y, f (fun i => b i (y i)) ∂Measure.pi μ₀)) := by
  choose E D hE hD hfin h using hb
  obtain ⟨R, hR⟩ := (isCompact_univ_pi hE).exists_bound_of_continuousOn hf.continuousOn
  let S := Set.univ.pi D
  have hS : MeasurableSet S := MeasurableSet.univ_pi hD
  have hμ : Measure.pi μ₀ S ≠ ∞ := by
    rw [show S = Set.univ.pi D from rfl, Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => (hfin i).ne
  let M := S.indicator (fun _ => max R 0)
  have hi : Integrable M (Measure.pi μ₀) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const (C := max R 0) hμ)
  refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hi ?_
  · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
    exact hf.measurable.comp (measurable_pi_iff.mpr fun i =>
      (ha i n).comp (measurable_pi_apply i))
  · filter_upwards [eventually_all.mpr h] with n hn
    refine Eventually.of_forall fun y => ?_
    by_cases hz : f (fun i => a i n (y i)) = 0
    · rw [hz, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
    · have hy : y ∈ S := fun i _ => (hn i y hz).2
      simp only [M, Set.indicator_of_mem hy]
      exact (hR _ (fun i _ => (hn i y hz).1)).trans (le_max_left _ _)
  · refine Eventually.of_forall fun y => ?_
    have hy : Tendsto (fun n i => a i n (y i)) atTop (𝓝 (fun i => b i (y i))) :=
      tendsto_pi_nhds.mpr (fun i => ht i (y i))
    exact (hf.tendsto _).comp hy

/-- Pull back a joint integral by a product of local changes of variables. -/
theorem integral_pi_equiv {Z : I → Type} [∀ i, MeasurableSpace (Z i)]
    (μ₀ : ∀ i, Measure (Y i)) (ν : ∀ i, Measure (Z i)) [∀ i, SigmaFinite (ν i)]
    (e : ∀ i, Y i ≃ᵐ Z i) (he : ∀ i, MeasurePreserving (e i) (μ₀ i) (ν i))
    (f : (∀ i, Z i) → ℂ) :
    (∫ y, f (fun i => e i (y i)) ∂Measure.pi μ₀) = ∫ z, f z ∂Measure.pi ν := by
  have h : MeasurePreserving (MeasurableEquiv.piCongrRight e) (Measure.pi μ₀) (Measure.pi ν) :=
    measurePreserving_pi μ₀ ν (f := fun i => e i) he
  exact h.integral_comp' f

end Product

open OrbitalLift
attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact component_secondCountable
  place_secondCountable place_locallyCompact
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [NumberField F] {v : Place F}
    {A : LocalTestData v} {i : A.I}

local instance pointMeasurable (C : Component (AtPlace F v)) : MeasurableSpace C.points := borel _
local instance pointBorel (C : Component (AtPlace F v)) : BorelSpace C.points := ⟨rfl⟩

abbrev Cosets (s : A.Reg i) := LeftQuotient (A.stabilizer i s)
abbrev orbit (s : A.Reg i) : Cosets s → (A.C i).points := (A.ordinary i).orbitFunction s.val id

def CentralTranslate {G : Type} [Group G] (K : Set G) (x : G) : Prop :=
  ∃ z, (∀ g, Commute z g) ∧ ∃ y ∈ K, z * y = x

theorem finite_on_compacts (m : A.Measures) (r : A.Reg i) :
    IsFiniteMeasureOnCompacts (m.quotient i r) := by
  have : (m.quotient i r).Regular := (m.orbit i r).compat.regular
  infer_instance

/-- First identify the quotient on the torus, then translate by a rational conjugator. -/
theorem identify_cosets (b : A.StableInputs) (ht : TorusCoherent b.measures)
    {r u w : A.Reg i} (h : A.stabilizer i u = A.stabilizer i r)
    (g : (A.C i).points) (hg : act g u.val = w.val) :
    ∃ e : Cosets r ≃ᵐ Cosets w,
      MeasurePreserving e (b.measures.quotient i r) (b.measures.quotient i w) ∧
        ∀ y, orbit w (e (Quotient.mk _ y)) = act y u.val := by
  obtain ⟨a, ha, ea⟩ := ht i r u h.symm
  obtain ⟨c, hc, ec⟩ := b.coherent i u w 1 g (fun _ => Commute.one_left _) (by rw [one_mul]; exact hg)
  refine ⟨a.trans c, hc.comp ha, fun y => ?_⟩
  rw [MeasurableEquiv.coe_trans, Function.comp_apply, ea, ec]
  change act (g⁻¹ * y) w.val = _
  rw [← hg, ← act_mul, mul_inv_cancel_left]

/-- Transport the chosen representatives together with the quotient measures.
The bounds hold on the original quotient, uniformly in the tail of the sequence. -/
theorem match_orbits (b : A.StableInputs) (ht : TorusCoherent b.measures)
    (hclosed : ∀ r : A.Reg i, IsClosedEmbedding (orbit r))
    (p : A.Reg i) (q : ℕ → A.Reg i)
    (hq : Tendsto (fun n => (q n).val) atTop (𝓝 p.val))
    (hc : ∀ n, A.stabilizer i (q n) = A.stabilizer i p)
    {K : Set (A.C i).points} (hK : IsCompact K) :
    ∃ e : ∀ n, Rep b p ≃ Rep b (q n), ∀ r : Rep b p,
      ∃ a : ∀ n, Cosets r.val ≃ᵐ Cosets (e n r).val,
        (∀ n, MeasurePreserving (a n) (b.measures.quotient i r.val)
          (b.measures.quotient i (e n r).val)) ∧
        (∀ y, Tendsto (fun n => orbit (e n r).val (a n y)) atTop (𝓝 (orbit r.val y))) ∧
        ∃ (E : Set (A.C i).points) (D : Set (Cosets r.val)),
          IsCompact E ∧ MeasurableSet D ∧ b.measures.quotient i r.val D < ∞ ∧
          ∀ᶠ n in atTop, ∀ y, CentralTranslate K (orbit (e n r).val (a n y)) →
            orbit (e n r).val (a n y) ∈ E ∧ y ∈ D := by
  obtain ⟨e, he⟩ := match_reps b p q hq hc
  refine ⟨e, fun r => ?_⟩
  obtain ⟨u, hu, hu'⟩ := he r
  choose g hg using fun n => (hu' n).2
  choose a ha ea using fun n => identify_cosets b ht (hu' n).1 (g n) (hg n)
  refine ⟨a, ha, ?_, ?_⟩
  · intro y
    induction y using Quotient.inductionOn with
    | h y =>
      simp only [ea]
      exact ((tendsto_const_nhds (x := y⁻¹)).mul hu).mul (tendsto_const_nhds (x := y))
  · obtain ⟨E, D, hE, hD, hd⟩ := compact_mod_center r.val.property hK
    have hpre := (hclosed r.val).isCompact_preimage hD
    have := finite_on_compacts b.measures r.val
    refine ⟨E, orbit r.val ⁻¹' D, hE,
      (hD.isClosed.preimage (hclosed r.val).continuous).measurableSet, hpre.measure_lt_top, ?_⟩
    filter_upwards [hu.eventually hd] with n hn
    intro y
    induction y using Quotient.inductionOn with
    | h y =>
      rw [ea]
      exact hn (commute_of_stab (hu' n).1) y

section Stable
variable {P : PlaceTests F} (V : Finset (Place F)) (b : P.Target) (j : ∀ v : V, (P v.val).I)

abbrev Transversal (p : ∀ v : V, (P v.val).Reg (j v)) :=
  ∀ v : V, Rep (b.atPlace v.val) (p v)

def jointIntegral (f : (∀ v : V, ((P v.val).C (j v)).points) → ℂ)
    (r : ∀ v : V, (P v.val).Reg (j v)) : ℂ :=
  ∫ y, f (fun v => orbit (r v) (y v))
    ∂Measure.pi (fun v : V => (b.atPlace v.val).measures.quotient (j v) (r v))

def jointSum (f : (∀ v : V, ((P v.val).C (j v)).points) → ℂ)
    (p : ∀ v : V, (P v.val).Reg (j v)) : ℂ :=
  ∑ r : Transversal V b j p, jointIntegral V b j f (fun v => (r v).val)

/-- Continuity of the unweighted sum along a product of fixed centralizer slices. -/
theorem tendsto_jointSum
    (hc : ∀ v : V, TorusCoherent (b.atPlace v.val).measures)
    (hσ : ∀ v : V, SigmaFiniteQuotients (b.atPlace v.val).measures)
    (hclosed : ∀ (v : V) (r : (P v.val).Reg (j v)), IsClosedEmbedding (orbit r))
    (f : (∀ v : V, ((P v.val).C (j v)).points) → ℂ) (hf : Continuous f)
    (hK : ∀ v : V, ∃ K : Set ((P v.val).C (j v)).points, IsCompact K ∧
      ∀ x, f x ≠ 0 → CentralTranslate K (x v))
    (s : ∀ v : V, (P v.val).Reg (j v)) (t : ℕ → ∀ v : V, (P v.val).Reg (j v))
    (ht : ∀ v : V, Tendsto (fun n => (t n v).val) atTop (𝓝 (s v).val))
    (hs : ∀ n v, (P v.val).stabilizer (j v) (t n v) = (P v.val).stabilizer (j v) (s v)) :
    Tendsto (fun n => jointSum V b j f (t n)) atTop (𝓝 (jointSum V b j f s)) := by
  choose K hk hk' using hK
  choose e he using fun v : V => match_orbits (b.atPlace v.val) (hc v) (hclosed v)
    (s v) (fun n => t n v) (ht v) (fun n => hs n v) (hk v)
  let E (n : ℕ) : Transversal V b j s ≃ Transversal V b j (t n) :=
    Equiv.piCongrRight (fun v => e v n)
  have eq (n : ℕ) : jointSum V b j f (t n) =
      ∑ r : Transversal V b j s, jointIntegral V b j f (fun v => (e v n (r v)).val) :=
    ((E n).sum_comp (fun r => jointIntegral V b j f (fun v => (r v).val))).symm
  simp_rw [eq]
  unfold jointSum
  refine tendsto_finsetSum _ fun r _ => ?_
  choose a ha hlim hd using fun v : V => he v (r v)
  let μ₀ (v : V) := (b.atPlace v.val).measures.quotient (j v) (r v).val
  let ν (n : ℕ) (v : V) := (b.atPlace v.val).measures.quotient (j v) (e v n (r v)).val
  have : ∀ v, SigmaFinite (μ₀ v) := fun v => hσ v ⟨j v, (r v).val⟩
  have : ∀ n v, SigmaFinite (ν n v) := fun n v => hσ v ⟨j v, (e v n (r v)).val⟩
  let w (v : V) (n : ℕ) := orbit (e v n (r v)).val ∘ a v n
  have hm (v : V) (n : ℕ) : Measurable (w v n) :=
    (hclosed v (e v n (r v)).val).continuous.measurable.comp (a v n).measurable
  have aux := tendsto_product μ₀ f hf w (fun v => orbit (r v).val) hm hlim
  refine (aux ?_).congr (fun n => ?_)
  · intro v
    obtain ⟨B, D, hB, hD, hfin, hbd⟩ := hd v
    refine ⟨B, D, hB, hD, hfin, ?_⟩
    filter_upwards [hbd] with n hn
    exact fun y hy => hn (y v) (hk' v _ hy)
  · exact integral_pi_equiv μ₀ (ν n) (fun v => a v n) (fun v => ha v n)
      (fun y => f (fun v => orbit (e v n (r v)).val (y v)))

end Stable
end Langlands.Stabilization.Ordinary.HeightRows.Slice
