import Langlands.Covering.KazhdanPatterson.KPSectionAuxiliaries
import Langlands.Covering.KazhdanPatterson.KPSectionRationalWindow

/-! # A two-place window for regular elliptic powers -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open _root_.Topology Global TraceFormula BaseChange JacquetLanglands Filter KTheory
open NumberField hiding FinitePlace InfinitePlace
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "V" => Global.FinitePlace K
local notation "W" => KTheory.NumberFieldPlace K
local notation "X" => RationalGL K (r+1)
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "B" => fun i => baseChange K (KTheory.placeCompletion K i) (r+1)

/-- Rational points for which the powered orbit can be detected, with
separate places for the cuspidal test and class isolation. -/
def HasKPSectionAuxiliaries (x : X) : Prop :=
  IsRegularElliptic (x ^ n) ∧ ∃ w i : V, w ≠ v ∧ i ≠ v ∧ i ≠ w ∧
    Nonempty (KPSectionAuxiliaries C v w x)

/-- An open condition at a single additional finite place forces ellipticity
of the rational power and provides the required auxiliary tests. -/
theorem kpSectionAuxiliaryWindow (y : (L) (.inl v)) :
    HasKPSectionRationalWindow (v := v) y (HasKPSectionAuxiliaries C v) := by
  have : Infinite V := Global.numberField_finitePlaces_infinite K
  have hv : ∀ᶠ w : V in cofinite, w ≠ v := (Set.finite_singleton v).compl_mem_cofinite
  have ht := eventually_adicAbv_eq_one (K := K) (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : K) ≠ 0)
  have h₂ := eventually_adicAbv_eq_one (K := K) (Nat.cast_ne_zero.mpr (NeZero.ne 2) : ((2 : ℕ) : K) ≠ 0)
  obtain ⟨w, hw, hn, htwo⟩ := (hv.and (ht.and h₂)).exists
  obtain ⟨i, hi, hiw⟩ := (hv.and (show ∀ᶠ i : V in cofinite, i ≠ w from
    (Set.finite_singleton w).compl_mem_cofinite)).exists
  obtain ⟨l,t,ha⟩ := exists_kpSectionAuxiliaryPair C w hn htwo
  obtain ⟨a,ha₁⟩ := ha.nonzero
  let S : Finset W := {.inl v, .inl w}
  let p : S := ⟨.inl v, by simp [S]⟩
  let q : S := ⟨.inl w, by simp [S]⟩
  have hpq : p ≠ q := fun he => hw (Sum.inl_injective (congrArg Subtype.val he.symm))
  let z : ∀ j : S, (L) j.val := Function.update (Function.update (fun _ => 1) p y) q a
  have hp : z p = y := by unfold z; erw [Function.update_of_ne hpq, Function.update_self]
  have hq : z q = a := Function.update_self ..
  refine ⟨S, p.property, z, hp, ?_⟩
  have he : ∀ᶠ b in 𝓝 z, l (b q) = 1 := by
    have h := ((continuous_apply q).tendsto z).eventually (ha.pair.linear.eventually_eq (z q))
    filter_upwards [h] with b hb
    exact hb.trans (hq ▸ ha₁)
  filter_upwards [he] with b hb
  rintro x rfl
  have hl : l ((B) (.inl w) x) ≠ 0 := ne_of_eq_of_ne hb one_ne_zero
  have hr : IsRegularElliptic (((B) (.inl w) x) ^ n) := ha.powered _ hl
  rw [← map_pow] at hr
  have hx := TraceFormula.isRegularElliptic_of_map (r+1)
    (algebraMap K (KTheory.placeCompletion K (.inl w))) (x ^ n) hr
  exact ⟨hx,w,i,hw,hi,hiw,exists_kpSectionAuxiliaries C v hx.1 ha hl⟩

end Langlands.KazhdanPatterson
