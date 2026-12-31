import Langlands.Covering.KazhdanPatterson.KPFixedCentrePositiveTransfer
import Langlands.Covering.KazhdanPatterson.KPFixedCentreThreeTypes

/-! # The positive trace ratio in the target fibre -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis
open scoped Classical

theorem IsKPPositiveScale.prod {S : Type*} {s : Finset S} {x y : S → ℂ}
    (h : ∀ v ∈ s, IsKPPositiveScale (x v) (y v)) :
    IsKPPositiveScale (∏ v ∈ s, x v) (∏ v ∈ s, y v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using IsKPPositiveScale.refl (1 : ℂ)
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    exact (h v (Finset.mem_insert_self ..)).mul (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem IsKPPositiveScale.cancel_left {x y z : ℂ} (h : IsKPPositiveScale (z * x) (z * y))
    (hz : z ≠ 0) : IsKPPositiveScale x y := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha,mul_left_cancel₀ hz (he.trans (mul_left_comm ..))⟩

variable {I S : Type} {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → S → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (ρ : ∀ v, Representation ℂ (G v) (V v)) (hρ : ∀ v, IsAdmissible (ρ v))
set_option quotPrecheck false
local notation "tr" => fun v f i => Character.distribution (μ v) (π i v) (hπ i v) f
local notation "src" => fun v => Character.distribution (μ v) (ρ v) (hρ v)
local notation "M" => fun v i => Nonempty ((π i v).Equiv (ρ v))

/-- In addition to a type comparison, the sum over all copies matching
away from `b` lies on the positive real ray of the prescribed character. -/
def HasKPPositiveFibre [Fintype S] (a b : S) (y : SchwartzBruhat (G b)) : Prop :=
  HasKPTypeComparison μ π hπ ρ hρ a b y ∧
  IsKPPositiveScale ((src) b y)
    (∑' i, Set.indicator {j | ∀ v, v ≠ b → (M) v j} ((tr) b y) i)

variable {μ π hπ ρ hρ} [Fintype S]
  (hir : ∀ i v, (π i v).IsIrreducible) (hiρ : ∀ v, (ρ v).IsIrreducible)
  {a b : S} {y : SchwartzBruhat (G b)}
include hir hiρ

/-- Finiteness transfers to any first test which selects only the same type. -/
theorem HasKPTypeComparison.finite_of_selecting (h : HasKPTypeComparison μ π hπ ρ hρ a b y)
    (hab : b ≠ a) {u : SchwartzBruhat (G a)} (ha : ∀ i, (tr) a u i ≠ 0 → (M) a i) :
    HasKPFiniteTestLists μ π hπ a b u y := by
  obtain ⟨_,T,A,B,u',x,z,rfl,_,hu,hx,hfin,ha',hr,hs⟩ := h
  have hsel (v : S) (hva : v ≠ a) (hvb : v ≠ b) :=
    (hr v hva hvb).levelSelector (μ v) (ρ v) (hρ v) (hiρ v)
      (fun j => π j v) (fun j => hπ j v) (fun j => hir j v)
  obtain ⟨j,_,hj,_⟩ := hfin.extract A B (M) u' x hab hu hx hsel (fun _ => z) hs
  obtain ⟨e⟩ := ha' j hj
  intro s
  apply (hfin s).subset
  intro i hi
  obtain ⟨d⟩ := ha i hi.1
  let f := d.trans e.symm
  refine ⟨?_,hi.2⟩
  change Character.distribution (μ a) (π i a) (hπ i a) (B a u') ≠ 0
  rw [Character.distribution_eq_of_equivariant (μ a) (π i a) (hπ i a) (π j a) (hπ j a)
    f.toLinearEquiv (fun g v => LinearMap.congr_fun (f.isIntertwining' g) v)]
  exact hj

/-- First isolate on the covering groups themselves, then realize the
isolating tests with positive factors in the comparison. -/
theorem HasKPTypeComparison.positiveFibre (h : HasKPTypeComparison μ π hπ ρ hρ a b y)
    (hab : b ≠ a) {T : S → Type} (A : ∀ v, T v → ℂ) (B : ∀ v, T v → SchwartzBruhat (G v))
    (u : T a) (t : T b) (ht : B b t = y) (hu : (src) a (B a u) ≠ 0)
    (ha : ∀ i, (tr) a (B a u) i ≠ 0 → (M) a i)
    (hsu : IsKPPositiveScale ((src) a (B a u)) (A a u))
    (hst : IsKPPositiveScale ((src) b y) (A b t))
    (hr : ∀ v, v ≠ a → v ≠ b → HasKPPositiveTraceRealization ((src) v) ((tr) v) (A v)
      (fun f => (tr) v (B v f))) {z : ℂ} (hz : IsKPPositiveWeight z)
    (hs : ∀ f : ∀ v, T v, HasSum (fun i => z * ∏ v, (tr) v (B v (f v)) i) (∏ v, A v (f v))) :
    HasKPPositiveFibre μ π hπ ρ hρ a b y := by
  refine ⟨h,?_⟩
  have hsel (v : S) : HasKPLevelSelector ((tr) v) ((src) v) ((tr) v) ((M) v) := by
    have hr' : HasKPTraceRealization ((src) v) ((tr) v) ((src) v) ((tr) v) :=
      ⟨1,one_ne_zero,fun x => ⟨x,(one_mul _).symm,fun _ => rfl⟩⟩
    exact hr'.levelSelector (μ v) (ρ v) (hρ v) (hiρ v) (fun i => π i v)
      (fun i => hπ i v) (fun i => hir i v)
  have hfin := h.finite_of_selecting hir hiρ hab ha
  obtain ⟨g,hga,hgb,hg,_,he⟩ := hfin.isolate (src) (fun _ f => f) (M) (B a u) y hab hu h.1
    (fun v _ _ => hsel v)
  let p := fun v => (src) v (g v)
  let q := fun v => (tr) v (g v)
  have step (v : S) : ∃ f : T v, IsKPPositiveScale (p v) (A v f) ∧
      ∀ i, q v i = (tr) v (B v f) i := by
    by_cases hva : v = a
    · subst v; exact ⟨u, by unfold p; rw [hga]; exact hsu, by unfold q; rw [hga]; exact fun _ => rfl⟩
    by_cases hvb : v = b
    · subst v; exact ⟨t, by unfold p; rw [hgb]; exact hst, by unfold q; rw [hgb, ht]; exact fun _ => rfl⟩
    obtain ⟨c,hc,hh⟩ := hr v hva hvb
    obtain ⟨f,hf,heq⟩ := hh (g v)
    exact ⟨f,by unfold p; rw [hf]; exact (hc.scale_mul _).symm,heq⟩
  choose f hf hq using step
  let X := {j | ∀ v, v ≠ b → (M) v j}
  let d := ∏ v ∈ Finset.univ.erase b, p v
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => hg v)
  have eq (i : I) : (∏ v, (tr) v (B v (f v)) i) = d * X.indicator ((tr) b y) i := by
    simp_rw [← hq]
    by_cases hi : i ∈ X
    · rw [Set.indicator_of_mem hi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
      congr 1
      · refine Finset.prod_congr rfl fun v hv => ?_
        obtain ⟨e⟩ := hi v (Finset.mem_erase.mp hv).1
        exact DFunLike.congr_fun (Character.distribution_eq_of_equivariant (μ v) (π i v) (hπ i v)
          (ρ v) (hρ v) e.toLinearEquiv (fun x w => LinearMap.congr_fun (e.isIntertwining' x) w)) _
      · unfold q; rw [hgb]
    rw [Set.indicator_of_notMem hi, mul_zero]
    by_contra hn
    obtain ⟨hia,_,hfree⟩ := (he i).mp fun v =>
      Finset.prod_ne_zero_iff.mp hn v (Finset.mem_univ v)
    apply hi
    intro v hvb
    by_cases hva : v = a
    · subst v; exact ha i hia
    exact hfree v hva hvb
  have ht' := (hs f).tsum_eq
  simp_rw [eq] at ht'
  rw [tsum_mul_left,tsum_mul_left] at ht'
  have hprod : IsKPPositiveScale (∏ v, p v) (∏ v, A v (f v)) :=
    IsKPPositiveScale.prod fun v _ => hf v
  have hp : (∏ v, p v) = d * (src) b y := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
    exact congrArg (d * ·) (congrArg ((src) b) hgb)
  rw [hp,← ht'] at hprod
  exact (hprod.trans (hz.scale_mul _).symm).cancel_left hd

end Langlands.KazhdanPatterson
