import Langlands.Covering.KazhdanPatterson.KPTraceInsertionWord

/-! # Restricting a Hecke word to a place and commuting it with the central average -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Filter Function Set
open scoped Pointwise Classical

section Place
variable {W I J : Type*}

/-- The subword at one place, retaining the order of the letters there. -/
def kpTracePlaceWord (v : W) (l : List (W × I)) : List I :=
  l.filterMap fun t => if t.1 = v then some t.2 else none

theorem kpTraceInsertWordAt.place [DecidableEq J] {X : W → Type*} [∀ w, MeasurableSpace (X w)]
    {G : J → Type*} [∀ v, Group (G v)] (ν : ∀ w, Measure (X w))
    (i : W → J) (hi : Injective i) (a : ∀ w, X w → G (i w)) (b : ∀ w, I → X w → ℂ)
    (l : List (W × I)) (u : ∀ v, G v → ℂ) (v : W) :
    kpTraceInsertWordAt (X := fun t : W × I => X t.1) (fun t => ν t.1) (fun t => i t.1)
      (fun t => a t.1) (fun t => b t.1 t.2) l u (i v) =
    kpTraceInsertWord (X := fun _ : I => X v) (fun _ => ν v) (fun _ => a v) (b v)
      (kpTracePlaceWord v l) (u (i v)) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨w,y⟩ := t
    by_cases h : w = v
    · subst w
      rw [show kpTracePlaceWord v ((v,y)::l) = y :: kpTracePlaceWord v l by
        simp [kpTracePlaceWord]]
      simp only [kpTraceInsertWordAt, List.foldr_cons, kpTraceInsertAt, update_self,
        kpTraceInsertWord] at ih ⊢
      rw [ih]
    · rw [show kpTracePlaceWord v ((w,y)::l) = kpTracePlaceWord v l by
        simp [kpTracePlaceWord, h]]
      simp only [kpTraceInsertWordAt, List.foldr_cons, kpTraceInsertAt,
        update_of_ne (show i v ≠ i w from fun e => h (hi e.symm))]
      exact ih
end Place

section Average
variable {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace (Subgroup.center G)]
  [BorelSpace (Subgroup.center G)]
  (μ : Measure (Subgroup.center G)) [SigmaFinite μ] [IsFiniteMeasureOnCompacts μ]
  {χ : Subgroup.center G →* ℂˣ} (hχ : Continuous χ)
  {f : G → ℂ} (hf : Continuous f) (hF : HasCompactSupport f)

include hχ hf hF in
theorem kpTraceInsert.center (ν : Measure X) [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν]
    {j : X → G} {b : X → ℂ} (hj : Continuous j) (hb : Continuous b) (hB : HasCompactSupport b) :
    centerAverage μ χ (kpTraceInsert ν j b f) = kpTraceInsert ν j b (centerAverage μ χ f) := by
  funext g
  have hZ : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let I := fun (z : Subgroup.center G) (x : X) => b x * f ((j x)⁻¹ * (z.val * g)) * (χ z : ℂ)
  have hI : Continuous (uncurry I) :=
    ((hb.comp continuous_snd).mul (hf.comp ((hj.comp continuous_snd).inv.mul
      ((continuous_subtype_val.comp continuous_fst).mul_const g)))).mul
      (Units.continuous_val.comp (hχ.comp continuous_fst))
  have hs : HasCompactSupport (uncurry I) := by
    have hK := ((hB.isCompact.image hj).mul hF.isCompact).mul (isCompact_singleton (x := g⁻¹))
    apply HasCompactSupport.of_support_subset_isCompact
      ((hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hK).prod hB.isCompact)
    rintro ⟨z,x⟩ h
    have ha : b x ≠ 0 := fun h0 => h (by simp [I, h0])
    have ht : f ((j x)⁻¹ * (z.val * g)) ≠ 0 := fun h0 => h (by simp [I, h0])
    exact ⟨⟨z.val * g, ⟨j x,⟨x,subset_closure ha,rfl⟩,_,subset_closure ht,mul_inv_cancel_left _ _⟩,
      g⁻¹, rfl, mul_inv_cancel_right _ _⟩, subset_closure ha⟩
  have he := integral_integral_swap (μ := μ) (ν := ν) (f := I)
    (hI.integrable_of_hasCompactSupport hs)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold I
    rw [integral_mul_const]
    rfl
  · apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [centerAverage, ← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold I
    rw [← mul_assoc (j x)⁻¹, Subgroup.mem_center_iff.mp z.property (j x)⁻¹, mul_assoc, mul_assoc]

include hχ hf hF in
theorem kpTraceInsertWord.center {I : Type*} (ν : Measure X) [SigmaFinite ν]
    [IsFiniteMeasureOnCompacts ν] {j : X → G} {b : I → X → ℂ} (hj : Continuous j)
    (hb : ∀ t, Continuous (b t)) (hB : ∀ t, HasCompactSupport (b t)) (l : List I) :
    let W := kpTraceInsertWord (X := fun _ : I => X) (fun _ => ν) (fun _ => j) b l
    centerAverage μ χ (W f) = W (centerAverage μ χ f) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have ht := kpTraceInsertWord.test (X := fun _ : I => X) (fun _ => ν) (fun _ => hj) hb hB hf hF l
    exact (kpTraceInsert.center μ hχ ht.1 ht.2 ν hj (hb y) (hB y)).trans
      (congrArg (kpTraceInsert ν j (b y)) ih)
end Average
end Langlands.KazhdanPatterson
