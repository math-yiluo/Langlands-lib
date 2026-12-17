import Langlands.Covering.KazhdanPatterson.KPFiniteTestProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # Local operator products as a single integral -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open List Filter

variable {A : Type} [Group A] {S : Type} {G : S → Type} [∀ p, Group (G p)]
    [∀ p, TopologicalSpace (G p)] [∀ p, IsTopologicalGroup (G p)]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : A →* (E →L[ℂ] E)) (j : ∀ p, G p →* A) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
    (hc : ∀ p x, Continuous fun g => π (j p g) x)
    (f : ∀ p, SchwartzBruhat (G p)) (x : E)

/-- The weighted orbit vector on the iterated product in the given order. -/
def kpFiniteTestListVector : (l : List S) → TProd G l → E
  | [], _ => x
  | i :: l, z => f i z.1 • π (j i z.1) (kpFiniteTestListVector l z.2)

omit [∀ p, IsTopologicalGroup (G p)] in
private theorem listVector_mk (l : List S) (y : ∀ i, G i) :
    kpFiniteTestListVector π j f x l (TProd.mk l y) =
      (l.map fun i => f i (y i)).prod • π (l.map fun i => j i (y i)).prod x := by
  induction l with
  | nil => simp [kpFiniteTestListVector]
  | cons i l ih =>
    simp only [kpFiniteTestListVector, TProd.fst_mk, TProd.snd_mk, ih, map_smul,
      List.map_cons, List.prod_cons, map_mul, mul_smul, mul_apply_eq_comp]

variable [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    (m : ∀ i, Measure (G i)) [∀ i, (m i).IsHaarMeasure] [∀ i, SigmaFinite (m i)]

omit [∀ i, SigmaFinite (m i)] in
include hn hc in
private theorem listVector_integrable (l : List S) :
    Integrable (kpFiniteTestListVector π j f x l) (Measure.tprod l m) := by
  induction l with
  | nil => rw [Measure.tprod_nil]; exact integrable_const x
  | cons i l ih =>
    have hact : Continuous (fun z : G i × E => π (j i z.1) z.2) := by
      apply continuous_prod_of_continuous_lipschitzWith' _ 1 _ (hc i)
      intro y
      have hiso : Isometry (π (j i y)) := by
        apply Isometry.of_dist_eq
        intro a b
        rw [dist_eq_norm, ← map_sub, hn, dist_eq_norm]
      exact hiso.lipschitzWith
    have hf := (f i).integrable (m i)
    have hid : AEStronglyMeasurable (fun y : G i => y) (m i) := continuous_id.aestronglyMeasurable
    rw [Measure.tprod_cons]
    refine (hf.norm.mul_prod ih.norm).mono' ?_ ?_
    · exact hf.aestronglyMeasurable.comp_fst.smul
        (hact.comp_aestronglyMeasurable (hid.comp_fst.prodMk ih.aestronglyMeasurable.comp_snd))
    · exact Eventually.of_forall fun z => by simp only [kpFiniteTestListVector, norm_smul, hn, le_refl]

variable [CompleteSpace E]
private theorem listVector_integral (l : List S) :
    (∫ z, kpFiniteTestListVector π j f x l z ∂Measure.tprod l m) =
      (l.map fun i => heckeOperator (m i) π (j i) hn (hc i) (f i)).prod x := by
  induction l with
  | nil => simp [kpFiniteTestListVector, Measure.tprod_nil]
  | cons i l ih =>
    have hi := listVector_integrable π j hn hc f x m l
    have hi' := listVector_integrable π j hn hc f x m (i :: l)
    refine (integral_prod (μ := m i) (ν := Measure.tprod l m) _ hi').trans ?_
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      heckeOperator_apply, ← ih]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [kpFiniteTestListVector, integral_smul, (π (j i y)).integral_comp_comm hi]

variable [Fintype S] [DecidableEq S]

omit [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)] [∀ p, IsTopologicalGroup (G p)]
    [∀ i, BorelSpace (G i)] [∀ i, SecondCountableTopology (G i)] [∀ i, (m i).IsHaarMeasure] in
private theorem listVector_measure (l : List S) (hd : l.Nodup) (hall : ∀ i, i ∈ l) :
    MeasurePreserving (MeasurableEquiv.piMeasurableEquivTProd (π := G) hd hall).symm
      (Measure.tprod l m) (Measure.pi m) := by
  refine ⟨MeasurableEquiv.measurable _, Eq.symm (Measure.pi_eq fun t _ => ?_)⟩
  rw [MeasurableEquiv.map_apply, MeasurableEquiv.piMeasurableEquivTProd_symm_apply,
    Set.elim_preimage_pi hd hall, Measure.tprod_tprod, ← List.prod_toFinset _ hd,
    show l.toFinset = Finset.univ by ext i; simp [hall i]]

/-- Integrate once over the product of the local groups. No commutativity is
needed when the translated group elements are multiplied in the same order. -/
theorem kpFiniteTestProduct.integral_ordered :
    kpFiniteTestProduct m π j hn hc f x =
      ∫ y, (∏ i, f i (y i)) • π (Finset.univ.toList.map fun i => j i (y i)).prod x ∂Measure.pi m := by
  let l : List S := Finset.univ.toList
  have hd : l.Nodup := Finset.nodup_toList _
  have hall : ∀ i, i ∈ l := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  unfold kpFiniteTestProduct
  rw [← listVector_integral π j hn hc f x m l, ← (listVector_measure m l hd hall).integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  have hz := listVector_mk π j f x l (TProd.elim' hall z)
  rw [TProd.mk_elim hd hall, ← List.prod_toFinset _ hd, show l.toFinset = Finset.univ by simp [l]] at hz
  exact hz

omit [∀ p, TopologicalSpace (G p)] [∀ p, IsTopologicalGroup (G p)] [∀ i, MeasurableSpace (G i)]
    [∀ i, BorelSpace (G i)] [∀ i, SecondCountableTopology (G i)] in
theorem kpFiniteTestProduct.ordered_eq (J : (∀ i, G i) →* A)
    (hj : ∀ i y, J (Pi.mulSingle i y) = j i y) (y : ∀ i, G i) :
    (Finset.univ.toList.map fun i => j i (y i)).prod = J y := by
  have aux (l : List S) (hd : l.Nodup) (k : S) :
      (l.map fun i => Pi.mulSingle i (y i)).prod k = if k ∈ l then y k else 1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.nodup_cons] at hd
      rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hd.2]
      by_cases h : k = i
      · subst k; simp [hd.1]
      · simp [h]
  have hy : (Finset.univ.toList.map fun i => Pi.mulSingle i (y i)).prod = y := by
    funext k
    simp only [aux _ (Finset.nodup_toList _) k, Finset.mem_toList, Finset.mem_univ, ite_true]
  simpa only [map_list_prod, List.map_map, Function.comp_def, hj] using congrArg J hy

theorem kpFiniteTestProduct.integral (J : (∀ i, G i) →* A)
    (hj : ∀ i y, J (Pi.mulSingle i y) = j i y) :
    kpFiniteTestProduct m π j hn hc f x =
      ∫ y, (∏ i, f i (y i)) • π (J y) x ∂Measure.pi m := by
  rw [kpFiniteTestProduct.integral_ordered]
  simp_rw [kpFiniteTestProduct.ordered_eq j J hj]

end Langlands.KazhdanPatterson
