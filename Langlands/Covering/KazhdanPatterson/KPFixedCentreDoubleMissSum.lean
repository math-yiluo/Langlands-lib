import Langlands.Covering.KazhdanPatterson.KPFixedCentreTargetFibre
import Langlands.Covering.KazhdanPatterson.KPFixedCentreMixedFibre

/-! # Integral sums over simultaneous mismatches -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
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

/-- The unweighted product on indices with exactly the two mismatches
`b,w`, extended by zero. -/
def kpDoubleMissTrace (b w : S) (y : SchwartzBruhat (G b)) (t : SchwartzBruhat (G w)) (i : I) : ℂ :=
  if (∀ v, v ≠ b → v ≠ w → Nonempty ((π i v).Equiv (ρ v))) ∧
      ¬ Nonempty ((π i b).Equiv (ρ b)) ∧ ¬ Nonempty ((π i w).Equiv (ρ w)) then
    Character.distribution (μ b) (π i b) (hπ i b) y * Character.distribution (μ w) (π i w) (hπ i w) t
  else 0

variable {μ π hπ ρ hρ} {a b w : S} {i : I} {L : Set (G w)}
local notation "tr" => fun v j => Character.distribution (μ v) (π j v) (hπ j v)
local notation "src" => fun v => Character.distribution (μ v) (ρ v) (hρ v)
local notation "M" => fun v j => Nonempty ((π j v).Equiv (ρ v))
local notation "E" => fun v j k => Nonempty ((π j v).Equiv (π k v))
variable [Fintype S] (hir : ∀ i v, (π i v).IsIrreducible) (hiρ : ∀ v, (ρ v).IsIrreducible)
  {y : SchwartzBruhat (G b)}
include hir hiρ

/-- Subtract the whole target fibre at `w` from the mixed cancellation.
Here `t` can be any test at `w`. -/
theorem HasKPTypeComparison.doubleMiss (h : HasKPTypeComparison μ π hπ ρ hρ a b y)
    (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w) (hi : ∀ v, v ≠ w → (M) v i)
    (hn : ¬ ∃ j, ∀ v, (M) v j)
    (hf : ∀ t, (Function.support (kpFibreTrace μ π hπ i w t)).Finite)
    (t : SchwartzBruhat (G w)) :
    (Function.support (kpDoubleMissTrace μ π hπ ρ b w y t)).Finite ∧
    HasSum (kpDoubleMissTrace μ π hπ ρ b w y t) (-((src) b y * kpFibreDistribution μ π hπ i w hf t)) := by
  obtain ⟨hm,hs⟩ := h.mixed hir hiρ hab haw hbw t
  have eq : kpDoubleMissTrace μ π hπ ρ b w y t = fun j => kpMixedTrace μ π hπ ρ b w y t j -
      (src) b y * kpFibreTrace μ π hπ i w t j := by
    funext j
    have hiff : (∀ v, v ≠ w → (E) v j i) ↔ ∀ v, v ≠ w → (M) v j := by
      constructor
      · intro h v hv
        obtain ⟨e⟩ := h v hv
        obtain ⟨d⟩ := hi v hv
        exact ⟨e.trans d⟩
      intro h v hv
      obtain ⟨e⟩ := h v hv
      obtain ⟨d⟩ := hi v hv
      exact ⟨e.trans d.symm⟩
    unfold kpDoubleMissTrace kpMixedTrace kpFibreTrace
    by_cases hj : ∀ v, v ≠ w → (M) v j
    · have hmj : ¬ (M) w j := by
        intro hw
        apply hn
        refine ⟨j,fun v => ?_⟩
        by_cases hv : v = w
        · subst v; exact hw
        exact hj v hv
      have hout : ∀ v, v ≠ b → v ≠ w → (M) v j := fun v _ => hj v
      obtain ⟨e⟩ := hj b hbw
      have he : ¬ ((∀ v, v ≠ b → v ≠ w → (M) v j) ∧ ¬ (M) b j ∧ ¬ (M) w j) :=
        fun h => h.2.1 ⟨e⟩
      rw [ite_eq_right he,ite_eq_left (And.intro hout hmj),ite_eq_left (hiff.mpr hj),
        Character.distribution_eq_of_equivariant (μ b) (π j b) (hπ j b) (ρ b) (hρ b)
          e.toLinearEquiv (fun g x => LinearMap.congr_fun (e.isIntertwining' g) x),sub_self]
    rw [ite_eq_right (mt hiff.mp hj),mul_zero,sub_zero]
    by_cases ho : ∀ v, v ≠ b → v ≠ w → (M) v j
    · have hb : ¬ (M) b j := by
        intro hb
        apply hj
        intro v hv
        by_cases h : v = b
        · subst v; exact hb
        exact ho v h hv
      by_cases hw : (M) w j
      · simp only [hw,not_true_eq_false,and_false,ite_false]
      rw [ite_eq_left (And.intro ho (And.intro hb hw)), ite_eq_left (And.intro ho hw)]
    simp only [ho,false_and,ite_false]
  rw [eq]
  refine ⟨(hm.union (hf t)).subset ?_,?_⟩
  · intro j hj
    by_contra hne
    simp only [Set.mem_union,Function.mem_support,not_or,not_not] at hne
    exact hj (by simp only [hne.1,hne.2,mul_zero,sub_zero])
  have hs' : HasSum (kpFibreTrace μ π hπ i w t) (kpFibreDistribution μ π hπ i w hf t) :=
    (summable_of_hasFiniteSupport (hf t)).hasSum
  rw [← zero_sub]
  exact hs.sub (hs'.mul_left ((src) b y))

/-- Without a full member, all double mismatches together give the
negative of a product on the first locus times the entire second test
space. The second factor is proportional to the target on its locus. -/
theorem kpDoubleMissSum {U₀ : Set (G b)} (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (hn : ¬ ∃ j, ∀ v, (M) v j)
    (hd : ∃ y : SchwartzBruhat (G b), Function.support y ⊆ U₀ ∧ (src) b y ≠ 0)
    (hb : ∀ y : SchwartzBruhat (G b), Function.support y ⊆ U₀ → (src) b y ≠ 0 →
      HasKPTypeComparison μ π hπ ρ hρ a b y)
    (he : ∃ t : SchwartzBruhat (G w), Function.support t ⊆ L ∧ (src) w t ≠ 0)
    (hw : ∀ t : SchwartzBruhat (G w), Function.support t ⊆ L → (src) w t ≠ 0 →
      HasKPTypeComparison μ π hπ ρ hρ a w t) :
    ∃ φ : Distribution (G w), HasKPTraceRay L ((src) w) φ ∧
      ∀ y : SchwartzBruhat (G b), Function.support y ⊆ U₀ → ∀ t : SchwartzBruhat (G w),
        (Function.support (kpDoubleMissTrace μ π hπ ρ b w y t)).Finite ∧
        HasSum (kpDoubleMissTrace μ π hπ ρ b w y t) (-((src) b y * φ t)) := by
  obtain ⟨g,hg,hg'⟩ := hd
  obtain ⟨u,hu,hu'⟩ := he
  obtain ⟨j,hj,_⟩ := (hw u hu hu').select hir hiρ haw
  obtain ⟨hf,c,hc,hs⟩ := (hb g hg hg').targetRay hir hiρ hab haw hbw hj ⟨u,hu,hu'⟩ hw
  refine ⟨kpFibreDistribution μ π hπ j w hf,⟨⟨u,hu,hu'⟩,c,hc,fun t ht => (hs t ht).tsum_eq⟩,?_⟩
  intro y hy t
  by_cases h : (src) b y = 0
  · have hsup : Function.support (y + g) ⊆ U₀ := by
      intro z hz
      by_contra hz'
      have hyz : y z = 0 := Classical.byContradiction fun h' => hz' (hy h')
      have hgz : g z = 0 := Classical.byContradiction fun h' => hz' (hg h')
      exact hz (show y z + g z = 0 by rw [hyz,hgz,zero_add])
    have hne : (src) b (y + g) ≠ 0 := by rwa [map_add,h,zero_add]
    obtain ⟨h₁,s₁⟩ := (hb (y+g) hsup hne).doubleMiss hir hiρ hab haw hbw hj hn hf t
    obtain ⟨h₂,s₂⟩ := (hb g hg hg').doubleMiss hir hiρ hab haw hbw hj hn hf t
    have eq : kpDoubleMissTrace μ π hπ ρ b w y t = fun k =>
        kpDoubleMissTrace μ π hπ ρ b w (y+g) t k - kpDoubleMissTrace μ π hπ ρ b w g t k := by
      funext k
      unfold kpDoubleMissTrace
      split <;> simp [map_add,add_mul]
    rw [eq]
    refine ⟨(h₁.union h₂).subset ?_,?_⟩
    · intro k hk
      by_contra hne
      simp only [Set.mem_union,Function.mem_support,not_or,not_not] at hne
      exact hk (by simp only [hne.1,hne.2,sub_zero])
    simpa only [map_add,h,zero_add,sub_self,zero_mul,neg_zero] using s₁.sub s₂
  exact (hb y hy h).doubleMiss hir hiρ hab haw hbw hj hn hf t

end Langlands.KazhdanPatterson
