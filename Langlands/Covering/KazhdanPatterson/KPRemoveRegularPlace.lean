import Langlands.Covering.KazhdanPatterson.KPIntegralDominatingPair
import Langlands.Covering.KazhdanPatterson.KPRegularIntegralWeights
import Langlands.Covering.KazhdanPatterson.KPRemoveAuxiliary

/-! # Removing the regular place from comparisons of matching tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.KPTracePlace
open BaseChange Unramified
open scoped Classical

variable {r n : ℕ} [NeZero n] {c : ℤ} {V ι : Type} [Fintype V]
  (P : V → KPTracePlace r n c) (s : ∀ v, (P v).TwistedModel)

/-- The coefficient of each regular trace, after normalizing at the other
places. The ordinary coefficient is at `none`. -/
def regularCoefficient (M : ι → ℕ) (a : ι → ∀ v, (P v).Term) (x : ∀ v, (P v).Test) :
    Option ι → ℂ
  | none => ∏ v, (P v).twistedLinear (s v) (x v)
  | some i => (M i : ℂ) * ∏ v, (P v).cover (a i v) (x v)

/-- Regular trace identities at one further place. The same local spectral
data work for all families of matching pairs. -/
def RegularComparison : Prop :=
  ∃ (I : Type) (M : I → ℕ) (a : I → ∀ v, (P v).Term) (l : Option I → ℕ)
    (m : Option I → Multiset (Fin (r+1) → ℂˣ)) (b : Option I → Fin (r+1) → ℂˣ)
    (spherical : Option I → Prop) (z : ℂˣ),
    (∀ i, l i ≠ 0) ∧ spherical none ∧ HasWeylJacquetSupport b spherical m ∧
    ∀ x : ∀ v, (P v).Test, (∀ v, (P v).Matches (x v)) →
      HasKPRegularWeightComparison l m (regularCoefficient P s M a x) ∧
      ∀ i, regularCoefficient P s M a x i ≠ 0 → m i ≠ 0 → ∏ j, (b i ^ l i) j = z

private theorem dominating (M : ι → ℕ) (a : ι → ∀ v, (P v).Term) (x : ∀ v, (P v).Test) :
    ∃ y : ∀ v, (P v).Test, (∀ v, (P v).Matches (y v)) ∧
      (∀ i, ∃ k : ℕ, regularCoefficient P s M a y (some i) = k) ∧
      ∀ i, regularCoefficient P s M a x (some i) ≠ 0 → regularCoefficient P s M a y (some i) ≠ 0 := by
  choose y d hy hd hne using fun v => integralDominatingPair (P v) (fun i => a i v) (x v)
  refine ⟨y,hy,fun i => ⟨M i * ∏ v, d v i, ?_⟩,?_⟩
  · simp only [regularCoefficient, hd, Nat.cast_mul, Nat.cast_prod]
  · intro i
    simp only [regularCoefficient, hd, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Nat.cast_ne_zero]
    exact fun h => ⟨h.1,fun v hv => hne v i (h.2 v hv)⟩

/-- Spherical isolation at the regular place gives an unweighted summable
comparison on the original places after repeating the indices and untwisting. -/
def RemoveRegularPlaceStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} {V : Type} [Fintype V] (P : V → KPTracePlace r n c)
    (s : ∀ v, (P v).TwistedModel), RegularComparison P s →
    ∃ (S : Type) (d : S → ∀ v, (P v).Term), Comparison P d

theorem removeRegularPlace : RemoveRegularPlaceStatement := by
  rintro r n _ c V _ P s ⟨I,M,a,l,m,b,sp,z,hl,hsp,hs,h⟩
  let label := fun i => Eigenvalues.power (Eigenvalues.ofTuple (b i)) (l i)
  let k := fun i => if sp (some i) ∧ label (some i) = label none then M i else 0
  refine ⟨Σ i, Fin (k i), ?_⟩
  apply untwistComparison P s (fun i : Σ j, Fin (k j) => a i.1)
  intro x hx
  obtain ⟨y,hy,hd,hne⟩ := dominating P s M a x
  have hr := kpRegularIntegralWeights (h y hy).1 hd hl b sp hsp hs
    (regularCoefficient P s M a x) (h x hx).1 hne z (h x hx).2
  apply kpTrace_hasSum_copies k (fun i => ∏ v, (P v).cover (a i v) (x v))
  refine hr.congr_fun fun i => ?_
  simp only [k, label, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, regularCoefficient]

end Langlands.KazhdanPatterson.KPTracePlace
