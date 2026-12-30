import Langlands.Endoscopy.EllipticSL2.RealHalfTrace
import Langlands.Endoscopy.EllipticSL2.RealProductTorusMatching

/-! # Identifying expansions on group tests -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}

/-- The finite point and the half-traces in the selected real coordinates. -/
def traceRow (v : Row d W) : LocalRow d W × (I → ℝ) :=
  (localize v, fun i => (realPart r v i).val.val.re)

theorem traceRow_injective (hS : S.Nonempty) :
    Function.Injective (traceRow r (d := d) (W := W)) := by
  intro v w h
  obtain ⟨u, hu⟩ := hS
  have he := congrFun (congrArg Subtype.val (congrArg Prod.fst h)) ⟨u, hu⟩
  apply Subtype.ext
  apply Cayley.coords_injective d
  exact Prod.ext
    ((algebraMap K (FiniteCompletion K u)).injective (congrArg (fun x => x.val.val.re) he))
    ((algebraMap K (FiniteCompletion K u)).injective (congrArg (fun x => x.val.val.im) he))

variable [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

theorem groupRows_factorsThrough (y : PureSource I S) :
    Function.FactorsThrough (groupRows r a t μ dt W y) (traceRow r) := by
  intro v w h
  obtain ⟨hl, hr⟩ := Prod.mk.inj h
  rw [groupRows_eq]
  change finiteTest d W y.2 (localize v) * ev _ (realPart r v) =
    finiteTest d W y.2 (localize w) * ev _ (realPart r w)
  rw [hl]
  apply congrArg (finiteTest d W y.2 (localize w) * ·)
  exact Finset.prod_congr rfl fun i _ =>
    testTransfer_eq_of_re_eq (μ i) (dt i) (realLambda (a i)) (t i) (y.1 i) (congrFun hr i)

theorem groupRows_sum_eq {b b' : Row d W →₀ ℂ}
    (hb : b.mapDomain (traceRow r) = b'.mapDomain (traceRow r)) (y : PureSource I S) :
    Finsupp.linearCombination ℂ (groupRows r a t μ dt W y) b =
      Finsupp.linearCombination ℂ (groupRows r a t μ dt W y) b' := by
  have hf := groupRows_factorsThrough r a t μ dt (W := W) y
  have he := congrArg (Finsupp.linearCombination ℂ
    (Function.extend (traceRow r) (groupRows r a t μ dt W y) 0)) hb
  rwa [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain,
    hf.extend_comp] at he

variable [∀ i, (dt i).IsHaarMeasure] (hW : IsOpen W)
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)

include hW in
theorem isolate_traceRow (s : Finset (Row d W)) (v : Row d W) :
    ∃ y : PureSource I S, groupRows r a t μ dt W y v = 1 ∧
      (∀ w ∈ s, traceRow r w ≠ traceRow r v → groupRows r a t μ dt W y w = 0) ∧
      ∀ j i e, (A j i e).orbit (y.1 i) = 0 := by
  classical
  choose f hf hzero hcentral using fun i =>
    exists_halfTrace_separator (μ i) (dt i) (t i) (a i) (realPart r v i)
      (realPart_regular r v i) (s.image fun w => (traceRow r w).2 i)
  obtain ⟨g, _, hg, hg'⟩ := finiteTest_separates hW (s.image localize) (localize v)
  have he (w : Row d W) : groupRows r a t μ dt W (f, g) w =
      finiteTest d W g (localize w) *
        ∏ i, (realTransfer (a i) (μ i) (dt i) (t i) (f i)).val (realPart r w i) :=
    congrFun (congrFun (groupRows_eq r a t μ dt (W := W)) (f, g)) w
  refine ⟨(f, g), ?_, ?_, fun j i e => hcentral i (A j i e)⟩
  · rw [he, hg, Finset.prod_eq_one (fun i _ => hf i), one_mul]
  · intro w hw hn
    rw [he]
    by_cases hl : localize w = localize v
    · have hne : (traceRow r w).2 ≠ (traceRow r v).2 := fun h => hn (Prod.ext hl h)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
        (hzero i (realPart r w i) (Finset.mem_image_of_mem _ hw) hi))
    · rw [hg' _ (Finset.mem_image_of_mem _ hw) hl, zero_mul]

variable [Nonempty I] [DecidableEq I] [Fintype J] (hinj : Function.Injective z)

include hW hinj in
theorem sourceExpansion_eq_iff {b b' : Row d W →₀ ℂ}
    {p p' : J → (I → Bool) → LocalRow d W →₀ ℂ} :
    sourceExpansion r hz A p a t b μ dt = sourceExpansion r hz A p' a t b' μ dt ↔
      b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) ∧ p = p' := by
  classical
  constructor
  · intro he
    have hb : b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) := by
      apply Finsupp.ext
      intro k
      by_cases hk : k ∈ Set.range (traceRow r (d := d) (W := W))
      · obtain ⟨v, rfl⟩ := hk
        obtain ⟨y, hv, ho, hc⟩ :=
          isolate_traceRow r a t μ dt hW hz A (b.support ∪ b'.support) v
        have aux (m : Row d W →₀ ℂ) (hm : m.support ⊆ b.support ∪ b'.support)
            (q : J → (I → Bool) → LocalRow d W →₀ ℂ) :
            sourceExpansion r hz A q a t m μ dt y = m.mapDomain (traceRow r) (traceRow r v) := by
          have hs : orbitalSum hz A (fun j e => finiteDistribution (q j e) y.2) y.1 = 0 := by
            let i := Classical.choice ‹Nonempty I›
            exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e _ =>
              mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (hc j i (e i)))
          rw [sourceExpansion, hs, add_zero]
          change Finsupp.linearCombination ℂ (groupRows r a t μ dt W y) m = _
          rw [Finsupp.linearCombination_apply, Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.sum]
          refine Finset.sum_congr rfl fun w hw => ?_
          by_cases h : traceRow r w = traceRow r v
          · rw [h, Finsupp.single_eq_same, groupRows_factorsThrough r a t μ dt y h,
              hv, smul_eq_mul, mul_one]
          · rw [Finsupp.single_eq_of_ne (Ne.symm h), ho w (hm hw) h, smul_zero]
        rw [← aux b Finset.subset_union_left p, ← aux b' Finset.subset_union_right p', he]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hk, Finsupp.mapDomain_of_notMem_range _ _ hk]
    refine ⟨hb, ?_⟩
    funext j e
    apply finiteDistribution_injective hW
    funext g
    have hs : (fun j e => finiteDistribution (p j e) g) =
        fun j e => finiteDistribution (p' j e) g := by
      apply orbitalSum_injective hz A hinj
      funext f
      have h := congrFun he (f, g)
      rw [sourceExpansion, sourceExpansion] at h
      exact add_left_cancel ((congrArg (· + orbitalSum hz A
        (fun j e => finiteDistribution (p j e) g) f) (groupRows_sum_eq r a t μ dt hb (f, g))).symm.trans h)
    exact congrFun (congrFun hs j) e
  · rintro ⟨hb, hp⟩
    subst p'
    funext y
    exact congrArg (· + orbitalSum hz A (fun j e => finiteDistribution (p j e) y.2) y.1)
      (groupRows_sum_eq r a t μ dt hb y)

include hW hinj in
theorem sourceExpansion_injective (hS : S.Nonempty) {b b' : Row d W →₀ ℂ}
    {p p' : J → (I → Bool) → LocalRow d W →₀ ℂ}
    (he : sourceExpansion r hz A p a t b μ dt = sourceExpansion r hz A p' a t b' μ dt) :
    b = b' ∧ p = p' := by
  obtain ⟨hb, hp⟩ := (sourceExpansion_eq_iff r a t μ dt hW hz A hinj).mp he
  refine ⟨Finsupp.ext fun v => ?_, hp⟩
  have hi := traceRow_injective r (d := d) (W := W) hS
  rw [← Finsupp.mapDomain_apply_of_injective hi b v, hb, Finsupp.mapDomain_apply_of_injective hi]

variable {H : Type*} [Fintype H] [DecidableEq J] (π : H → J)
  (p : J → (I → Bool) → LocalRow d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ)
  (b b' : Row d W →₀ ℂ)

include hW hinj in
theorem sourceExpansion_eq_transferred_iff :
    sourceExpansion r hz A p a t b μ dt = transferredExpansion r (z := z) π a t μ dt c b' ↔
      b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) ∧
        CalibratedOrbits r a t μ dt π hz A p c := by
  obtain ⟨p₀, hp₀, hu⟩ := existsUnique_calibratedOrbits r a t μ dt π c hz A
  rw [← sourceExpansion_eq_transferred r a t μ dt π c b' hz A p₀ hp₀,
    sourceExpansion_eq_iff r a t μ dt hW hz A hinj]
  exact and_congr_right fun _ => ⟨fun h => h.symm ▸ hp₀, hu p⟩

include hW hinj in
theorem matching_expansions_iff [Fact (¬ IsSquare d)] :
    (∀ (l : PureSource I S →₀ ℂ) (q : PureTorus r d S →₀ ℂ),
      RegularAgreement r a t μ dt W l q →
        Finsupp.linearCombination ℂ (sourceExpansion r hz A p a t b μ dt) l =
          Finsupp.linearCombination ℂ (torusExpansion r c b' (z := z) π) q) ↔
      b.mapDomain (traceRow r) = b'.mapDomain (traceRow r) ∧
        CalibratedOrbits r a t μ dt π hz A p c := by
  rw [← sourceExpansion_eq_transferred_iff r a t μ dt hW hz A hinj π p c b b']
  constructor
  · intro h
    funext y
    have he := h _ _ (regularAgreement_mapDomain r a t μ dt (Finsupp.single y 1) (W := W))
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul] at he
    exact he
  · intro he l q h
    rw [he, torusExpansion_of_regularAgreement r a t μ dt l q π c b' hW h]

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
