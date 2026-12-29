import Langlands.Covering.KazhdanPatterson.KPFixedCentreFibreRelation
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTypeSequence

/-! # The sum of traces in the target fibre -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis
open scoped Classical

variable {I S : Type} {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → S → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (ρ : ∀ v, Representation ℂ (G v) (V v)) (hρ : ∀ v, IsAdmissible (ρ v))
set_option quotPrecheck false

/-- Pointwise finiteness suffices for the sum over copies in a fixed
fibre to be an algebraic distribution on the whole local test space. -/
def kpFibreDistribution (i : I) (w : S)
    (hf : ∀ t, (Function.support (kpFibreTrace μ π hπ i w t)).Finite) : Distribution (G w) where
  toFun t := ∑' j, kpFibreTrace μ π hπ i w t j
  map_add' f g := by
    rw [← (summable_of_hasFiniteSupport (hf f)).tsum_add (summable_of_hasFiniteSupport (hf g))]
    apply tsum_congr
    intro j
    unfold kpFibreTrace
    split <;> simp [map_add]
  map_smul' c f := by
    change (∑' j, kpFibreTrace μ π hπ i w (c • f) j) = c * ∑' j, kpFibreTrace μ π hπ i w f j
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    unfold kpFibreTrace
    split <;> simp [map_smul,smul_eq_mul]

variable {μ π hπ ρ hρ} {a b w : S} {i : I} {L : Set (G w)}
local notation "tr" => fun v j => Character.distribution (μ v) (π j v) (hπ j v)
local notation "src" => fun v => Character.distribution (μ v) (ρ v) (hρ v)
local notation "M" => fun v j => Nonempty ((π j v).Equiv (ρ v))
variable [Fintype S] (hir : ∀ i v, (π i v).IsIrreducible) (hiρ : ∀ v, (ρ v).IsIrreducible)
  {y : SchwartzBruhat (G b)}
include hir hiρ

/-- Isolate the entire fibre of the target under omission of `b`.
A comparison for `y` forces a nonzero unweighted trace sum there. -/
theorem HasKPTypeComparison.targetSum (h : HasKPTypeComparison μ π hπ ρ hρ a b y)
    (hab : b ≠ a) (hi : ∀ v, v ≠ b → (M) v i) :
    (∑' j, kpFibreTrace μ π hπ i b y j) ≠ 0 := by
  obtain ⟨_,T,A,B,u,x,z,rfl,_,hu,hx,hfin,ha,hr,hs⟩ := h
  have hsel (v : S) (hva : v ≠ a) (hvb : v ≠ b) :=
    (hr v hva hvb).levelSelector (μ v) (ρ v) (hρ v) (hiρ v)
      (fun j => π j v) (fun j => hπ j v) (fun j => hir j v)
  obtain ⟨t,_,htb,ht,_,he⟩ := hfin.isolate A B (M) u x hab hu hx hsel
  let C := fun v j => (tr) v j (B v (t v))
  let c := z * ∏ v ∈ Finset.univ.erase b, C v i
  have eq (j : I) : z * (∏ v, C v j) = c * kpFibreTrace μ π hπ i b (B b x) j := by
    unfold kpFibreTrace
    split
    · next heq =>
      have hrest : (∏ v ∈ Finset.univ.erase b, C v j) = ∏ v ∈ Finset.univ.erase b, C v i := by
        refine Finset.prod_congr rfl fun v hv => ?_
        obtain ⟨f⟩ := heq v (Finset.mem_erase.mp hv).1
        exact DFunLike.congr_fun (Character.distribution_eq_of_equivariant (μ v) (π j v) (hπ j v)
          (π i v) (hπ i v) f.toLinearEquiv (fun g y => LinearMap.congr_fun (f.isIntertwining' g) y)) _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b),hrest,← mul_assoc]
      change c * (tr) b j (B b (t b)) = _
      rw [htb]
    · next hne =>
      rw [mul_zero]
      by_contra hj
      obtain ⟨hju,_,hjP⟩ := (he j).mp fun v =>
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hj) v (Finset.mem_univ v)
      apply hne
      intro v hvb
      obtain ⟨g⟩ := hi v hvb
      have hm : (M) v j := by
        by_cases hva : v = a
        · subst v
          exact ha j hju
        exact hjP v hva hvb
      obtain ⟨f⟩ := hm
      exact ⟨f.trans g.symm⟩
  have sum : HasSum (fun j => c * kpFibreTrace μ π hπ i b (B b x) j) (∏ v, A v (t v)) :=
    (hs t).congr_fun (fun j => (eq j).symm)
  intro hn
  have hz := sum.tsum_eq
  rw [tsum_mul_left,hn,mul_zero] at hz
  exact (Finset.prod_ne_zero_iff.mpr (fun v _ => ht v)) hz.symm

/-- The comparison at `b` bounds the support of the target fibre at `w`
on every test. Comparisons at `w` give one nonzero proportionality
constant on the specified locus, allowing the comparison data to vary
with the detecting test. -/
theorem HasKPTypeComparison.targetRay (h : HasKPTypeComparison μ π hπ ρ hρ a b y)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w) (hi : ∀ v, v ≠ w → (M) v i)
    (hd : ∃ t : SchwartzBruhat (G w), Function.support t ⊆ L ∧ (src) w t ≠ 0)
    (hw : ∀ t : SchwartzBruhat (G w), Function.support t ⊆ L → (src) w t ≠ 0 →
      HasKPTypeComparison μ π hπ ρ hρ a w t) :
    (∀ t, (Function.support (kpFibreTrace μ π hπ i w t)).Finite) ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ t : SchwartzBruhat (G w), Function.support t ⊆ L →
      HasSum (kpFibreTrace μ π hπ i w t) (c * (src) w t) := by
  have hib : (tr) b i y ≠ 0 := by
    obtain ⟨e⟩ := hi b hbw
    change Character.distribution (μ b) (π i b) (hπ i b) y ≠ 0
    rw [Character.distribution_eq_of_equivariant (μ b) (π i b) (hπ i b) (ρ b) (hρ b)
      e.toLinearEquiv (fun g x => LinearMap.congr_fun (e.isIntertwining' g) x)]
    exact h.1
  have hf := h.finiteFibre hir hiρ hab haw hbw (hi a haw.symm) hib
  have hray : HasKPTraceRay L ((src) w) (kpFibreDistribution μ π hπ i w hf) := by
    apply HasKPTraceRay.of_detection hd
    intro t ht hn
    exact (hw t ht hn).targetSum hir hiρ haw hi
  obtain ⟨c,hc,he⟩ := hray.2
  refine ⟨hf,c,hc,fun t ht => ?_⟩
  rw [← he t ht]
  exact (summable_of_hasFiniteSupport (hf t)).hasSum

end Langlands.KazhdanPatterson
