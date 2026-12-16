import Langlands.Covering.KazhdanPatterson.KPJointFiniteWord

/-! # Ordered finite translations of the full joint covering test -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory BaseChange JacquetLanglands TraceFormula Global Filter KTheory KPArchRadial
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction

section Insertion
variable {W : Type*} {X : W → Type*} [∀ t, MeasurableSpace (X t)] {Y : Type*} [Group Y]
  (ν : ∀ t, Measure (X t)) (j : ∀ t, X t → Y) (b : ∀ t, X t → ℂ)

theorem kpTraceInsertWord.mul_invariant (l : List W) (u v : Y → ℂ)
    (hv : ∀ t x g, v ((j t x)⁻¹ * g) = v g) :
    kpTraceInsertWord ν j b l (u * v) = kpTraceInsertWord ν j b l u * v := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change kpTraceInsert (ν t) (j t) (b t) (kpTraceInsertWord ν j b l (u * v)) =
      kpTraceInsert (ν t) (j t) (b t) (kpTraceInsertWord ν j b l u) * v
    rw [ih]
    funext g
    rw [Pi.mul_apply, kpTraceInsert, kpTraceInsert, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    rw [Pi.mul_apply, hv, mul_assoc]
end Insertion

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
  (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
  (a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
  {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
  {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "B" => fun w : KTheory.NumberFieldPlace K => ((D).localCocycle w).Extension

/-- The joint archimedean evaluation in a covering test, without the local weights. -/
def kpJointArchFactor (g : E) : ℂ := a (fun v => (T v).point (g.right (.inr v)))

theorem kpJointArchFactor.finite (v : FinitePlace K) (x : (B) (.inl v)) (g : E) :
    kpJointArchFactor T a (((D).localEmbedding (.inl v) x)⁻¹ * g) = kpJointArchFactor T a g := by
  rw [← map_inv]
  refine congrArg a (funext fun w => congrArg (T w).point ?_)
  change (((D).localEmbedding (.inl v) x⁻¹).right * g.right) (.inr w) = g.right (.inr w)
  rw [(D).localEmbedding_right, RestrictedProduct.mul_apply,
    RestrictedProduct.mulSingle_eq_of_ne _ _ (by simp), one_mul]

section Word
variable {W : Type} {X : W → Type} [∀ t, MeasurableSpace (X t)]
  (ν : ∀ t, Measure (X t)) (i : W → FinitePlace K)
  (j : ∀ t, X t → (C.datum.localCocycle (.inl (i t))).Extension) (b : ∀ t, X t → ℂ)
  (l : List W)
local notation "Q" => fun v : FinitePlace K => (B) (.inl v)

theorem kpJointWeights.insert :
    kpJointWeights T (kpTraceInsertWordAt («G» := Q) ν i j b l u) =
      kpTraceInsertWordAt («G» := B) ν (fun t => .inl (i t)) j b l (kpJointWeights T u) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    change kpJointWeights T (kpTraceInsertAt (Y := Q) (ν t) (i t) (j t) (b t)
      (kpTraceInsertWordAt _ _ _ _ l u)) =
      kpTraceInsertAt (Y := B) (ν t) (.inl (i t)) (j t) (b t)
        (kpTraceInsertWordAt _ _ _ _ l (kpJointWeights T u))
    rw [← ih]
    funext w
    cases w with
    | inl v =>
      by_cases hv : v = i t
      · subst v
        simp only [kpJointWeights, kpTraceInsertAt, Function.update_self]
      · simp only [kpJointWeights, kpTraceInsertAt, Function.update_of_ne hv,
          Function.update_of_ne (show (Sum.inl v : KTheory.NumberFieldPlace K) ≠ .inl (i t) from
            fun h => hv (Sum.inl.inj h))]
    | inr v => simp [kpJointWeights, kpTraceInsertAt]

theorem kpJointFiniteData.cover_insert (h : kpJointFiniteData C f u) :
    kpJointFullCoverTest T a (kpTraceInsertWordAt («G» := Q) ν i j b l u) =
      kpTraceInsertWord ν (fun t => (D).localEmbedding (.inl (i t)) ∘ j t) b l
        (kpJointFullCoverTest T a u) := by
  change (D).restrictedTensor (kpJointWeights T _) * kpJointArchFactor T a =
    kpTraceInsertWord ν _ b l ((D).restrictedTensor (kpJointWeights T u) * kpJointArchFactor T a)
  rw [kpJointWeights.insert, kpTraceInsertWordAt.tensor ν (fun t => .inl (i t)) j b (h.weights T) l]
  exact (kpTraceInsertWord.mul_invariant ν (fun t => (D).localEmbedding (.inl (i t)) ∘ j t) b l _ _
    (fun t x => kpJointArchFactor.finite T a (i t) (j t x))).symm
end Word

variable {V : Finset (FinitePlace K)} {G : {v // v ∉ V} → Type}
  [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)] [∀ w, IsTopologicalGroup (G w)]
  [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure]
  (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
  (F : ∀ w, Fin 3 → Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w))
  (p : ∀ w : {v // v ∉ V}, G w → (C.datum.localCocycle (.inl w.val)).Extension)
local notation "Letter" => {v // v ∉ V} × Fin 3 × Bool

theorem kpJointFiniteData.cover_word (h : kpJointFiniteData C f u) (l : List Letter) :
    kpJointFullCoverTest T a (kpJointWordCover C ν U hU F p l u) =
      kpTraceInsertWord (X := fun t : Letter => G t.1) (fun t => ν t.1)
        (fun t => (D).localEmbedding (.inl t.1.val) ∘ p t.1)
        (fun t => ⇑(kpTraceWordTest (m := 1) ν U hU F t)) l (kpJointFullCoverTest T a u) :=
  h.cover_insert (X := fun t : Letter => G t.1) T a (fun t => ν t.1) (fun t => t.1.val)
    (fun t => p t.1) (fun t => ⇑(kpTraceWordTest (m := 1) ν U hU F t)) l

end Langlands.KazhdanPatterson
