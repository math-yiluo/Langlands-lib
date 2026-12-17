import Langlands.Covering.KazhdanPatterson.KPSectionAuxiliaryWindow
import Langlands.Covering.KazhdanPatterson.KPSectionTensorIsolation
import Langlands.Covering.KazhdanPatterson.KPArchComplexSmoothing

/-! # Assembling finite auxiliary tests with the complex power factors -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open Global BaseChange JacquetLanglands Filter KTheory KPArchRadial KPArchRadial.ComplexPlace
open NumberField hiding FinitePlace InfinitePlace
open GeneralLinear (scalar)
open _root_.MeasureTheory
open scoped Classical Matrix.Norms.Operator NNReal
attribute [local instance] trivialCoefficientAction
private local instance : MeasurableSpace ℝ≥0ˣ := borel _

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ (r+1) c}
local notation "V" => Global.FinitePlace K
local notation "W" => KTheory.NumberFieldPlace K
local notation "D" => C.datum
local notation "H" => GeneralLinear (r+1) ℂ
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "τ" => (D).localCocycle
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "hr" => Nat.succ_ne_zero r
local notation "Tensors" => ∀ i : W, (L) i → ℂ
local notation "Covers" => ∀ i : W, (τ i).Extension → ℂ

private theorem scalar_unitary (b : ℂˣ) (hb : b ^ n = 1) :
    (scalar b : H).val ∈ Matrix.unitaryGroup (Fin (r+1)) ℂ := by
  have hn : ‖b.val‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, hb, Units.val_one]) (NeZero.ne n)
  have he : star (scalar b : H).val = (scalar b⁻¹ : H).val := by
    change star (Matrix.diagonal fun _ : Fin (r+1) => b.val) = Matrix.diagonal (fun _ => (b⁻¹).val)
    ext i j
    by_cases h : i = j <;> simp [Matrix.star_apply, h, eq_comm,
      Units.val_inv_eq_inv_val, Complex.inv_eq_conj hn]
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [he, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

variable [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  (m : Measure (GeneralLinear (r+1) ℂ)) [m.IsHaarMeasure]

/-- Each scalar root of unity acts by a unitary matrix in the complex model. -/
theorem kpSection_linearPower_scalar (i : NumberField.InfinitePlace K) (R : ℝ)
    (a : (KTheory.placeCompletion K (.inr i))ˣ) (ha : a ^ n = 1) (g : (L) (.inr i)) :
    linearPower (IsTotallyComplex.isComplex i) m n R 0 (scalar a * g) =
      linearPower (IsTotallyComplex.isComplex i) m n R 0 g := by
  let h := IsTotallyComplex.isComplex i
  let e := linearModel h (r+1)
  let φ : KTheory.placeCompletion K (.inr i) →+* ℂ := (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex h).toRingHom
  let b := Units.map φ.toMonoidHom a
  have hb : b ^ n = 1 := by unfold b; rw [← map_pow, ha, map_one]
  have he : e (scalar a) = scalar b := Matrix.GeneralLinearGroup.map_scalar φ a
  let U : Matrix.unitaryGroup (Fin (r+1)) ℂ := ⟨_, scalar_unitary b hb⟩
  rw [linearPower_zero, linearPower_zero, map_mul, he, Units.val_mul]
  have hU := weightedRadialCutoff_mul_unitary (NeZero.pos n) R (e g).isUnit U 1
  rwa [show (1 : Matrix.unitaryGroup (Fin (r+1)) ℂ).val = 1 from rfl, mul_one] at hU

namespace KPSectionAuxiliaries
variable {v w : Global.FinitePlace K} {x : RationalGL K (r+1)}
  (P : KPSectionAuxiliaries C v w x)

/-- The tensor inserts `l,t` at the distinguished place, uses `P` at the
other finite places, and takes the indicated power at each complex place. -/
structure Assembled (l : (L) (.inl v) → ℂ) (t : (τ (.inl v)).Extension → ℂ)
    (j : ℕ) (f : Tensors) (u : Covers) : Prop where
  linear : f (.inl v) = l
  cover : u (.inl v) = t
  away : ∀ i ≠ v, f (.inl i) = P.f i ∧ u (.inl i) = P.u i
  arch : HasArchPowerFactors C m (kpSectionDetectionRadius n x) j f u

theorem exists_assembled (l : (L) (.inl v) → ℂ) (t : (τ (.inl v)).Extension → ℂ) (j : ℕ) :
    ∃ f u, P.Assembled m l t j f u := by
  obtain ⟨f,u,h,hl,ht⟩ := HasArchPowerFactors.extend C m (kpSectionDetectionRadius n x) j
    (Function.update P.f v l) (Function.update P.u v t)
  exact ⟨f,u,(hl v).trans (Function.update_self ..),(ht v).trans (Function.update_self ..),
    fun i hi => ⟨(hl i).trans (Function.update_of_ne hi _ _),
      (ht i).trans (Function.update_of_ne hi _ _)⟩,h⟩

variable {m P} {l : GeneralLinear (r+1) (KTheory.placeCompletion K (.inl v)) → ℂ}
  {t : (C.datum.localCocycle (.inl v)).Extension → ℂ} {j : ℕ}
  {f : ∀ i : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ}
  {u : ∀ i : KTheory.NumberFieldPlace K, (C.datum.localCocycle i).Extension → ℂ}

theorem Assembled.factors (h : P.Assembled m l t j f u) (hl : C.LocalTest (.inl v) l t) :
    letI := C.topology
    kpTraceTensorFactors D C.ε.val f u := by
  apply C.tensorFactors_of_tail f u
  · rintro (i | i)
    · by_cases hi : i = v
      · subst i; rw [h.linear, h.cover]; exact hl
      rw [(h.away i hi).1,(h.away i hi).2]; exact (P.pair i).test
    · exact h.arch.localTest i
  · have he : ∀ᶠ i : V in cofinite, f (.inl i) = kpTraceLinearTailUnit (.inl i) ∧
        u (.inl i) = kpTraceTailUnit D C.ε.val (.inl i) := by
      filter_upwards [P.tail, (Set.finite_singleton v).compl_mem_cofinite] with i hi hne
      rw [(h.away i hne).1,(h.away i hne).2]; exact hi
    apply eventually_cofinite.mpr
    apply (((eventually_cofinite.mp he).image Sum.inl).union (Set.finite_range Sum.inr)).subset
    rintro (i | i) hi
    · exact Or.inl ⟨i,hi,rfl⟩
    · exact Or.inr ⟨i,rfl⟩

theorem Assembled.scalar_invariant (h : P.Assembled m l t 0 f u)
    (hl : ∀ a : (KTheory.placeCompletion K (.inl v))ˣ, a ^ n = 1 → ∀ g, l (scalar a * g) = l g) :
    ∀ (i : W) (a : (KTheory.placeCompletion K i)ˣ), a ^ n = 1 →
      ∀ g, f i (scalar a * g) = f i g := by
  rintro (i | i)
  · by_cases hi : i = v
    · subst i; rw [h.linear]; exact hl
    rw [(h.away i hi).1]; exact (P.pair i).scalar_invariant
  · rw [h.arch.1 i]; exact kpSection_linearPower_scalar m i _

variable (P m) in
include P in
/-- Choose the auxiliary factors so that the initial split averages separate
one power orbit. All finite factors away from the cut stay fixed. -/
theorem isolate (i : V) (hi : i ≠ v) (hw : i ≠ w) (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    (hx : IsRegularSemisimple (x ^ n)) (hl : C.LocalTest (.inl v) l t)
    (hiL : ∀ a : (KTheory.placeCompletion K (.inl v))ˣ, a ^ n = 1 → ∀ g, l (scalar a * g) = l g) :
    letI := C.topology
    letI := C.group
    ∃ P' : KPSectionAuxiliaries C v w x, ∀ {f : Tensors} {u : Covers},
      P'.Assembled m l t 0 f u → KPSectionIsolatedPair C
        (kpTraceAdelicLinearTest hr n α 1 f) (kpTraceAdelicCoverTest D C.levels C.proj hr hA α 1 u) x := by
  let := C.topology
  let := C.group
  obtain ⟨f,u,h⟩ := P.exists_assembled m l t 0
  obtain ⟨A,ha,hA'⟩ := exists_kpSectionTensorIsolation C (Nat.succ_pos r) α i hx (h.factors hl)
  obtain ⟨P',hp,hf,hu⟩ := P.cut i hw A ha
  refine ⟨P', fun {f' u'} h' => hA' f' u' ?_ (h'.factors hl) (h'.scalar_invariant hiL)⟩
  apply kpSection_tensorCutAt C i A
  · rintro (k | k) hk
    · by_cases he : k = v
      · subst k; rw [h'.linear,h.linear,h'.cover,h.cover]; exact ⟨rfl,rfl⟩
      rw [(h'.away k he).1,(h'.away k he).2,(h.away k he).1,(h.away k he).2]
      exact hp k fun he => hk (congrArg Sum.inl he)
    · rw [h'.arch.1 k,h.arch.1 k,h'.arch.2 k,h.arch.2 k]; exact ⟨rfl,rfl⟩
  · rw [(h'.away i hi).1,(h.away i hi).1,hf]
  · rw [(h'.away i hi).2,(h.away i hi).2,hu]

end KPSectionAuxiliaries
end Langlands.KazhdanPatterson
