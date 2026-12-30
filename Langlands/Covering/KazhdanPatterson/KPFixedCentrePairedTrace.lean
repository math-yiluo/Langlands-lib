import Langlands.Covering.KazhdanPatterson.KPFixedCentreDoubleMissSum

/-! # Two trace identities with common multiplicities -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis
open scoped Classical

section Paired
variable {I G H : Type} [TopologicalSpace G] [TopologicalSpace H]

/-- The sum over `W` is locally finite on all tests at the second place
and agrees with a nonzero multiple of `q` on `L`. It is also the second
factor, up to sign, of the product sum over `D` when the first test is
supported on `U`. -/
def HasKPMixedCancellation (U : Set G) (L : Set H) (p : Distribution G) (q : Distribution H)
    (χ : I → Distribution G) (ψ : I → Distribution H) (W D : Set I) : Prop :=
  ∃ φ : Distribution H, HasKPTraceRay L q φ ∧
    ∀ t : SchwartzBruhat H, (Function.support (W.indicator (fun i => ψ i t))).Finite ∧
      HasSum (W.indicator (fun i => ψ i t)) (φ t) ∧
      ∀ y : SchwartzBruhat G, Function.support y ⊆ U →
        (Function.support (D.indicator (fun i => χ i y * ψ i t))).Finite ∧
        HasSum (D.indicator (fun i => χ i y * ψ i t)) (-(p y * φ t))

/-- The two identities use the same double exceptions with the same
multiplicities, even off the intersection of the test restrictions. -/
def HasKPPairedTrace (U : Set G) (L : Set H) (p : Distribution G) (q : Distribution H)
    (χ : I → Distribution G) (ψ : I → Distribution H) (B W D : Set I) : Prop :=
  HasKPMixedCancellation U L p q χ ψ W D ∧ HasKPMixedCancellation L U q p ψ χ B D

/-- The proportionality constants for the two single sums coincide.
On the intersection the double sum uses the negative of that constant. -/
theorem HasKPPairedTrace.common_scalar {U : Set G} {L : Set H} {p : Distribution G} {q : Distribution H}
    {χ : I → Distribution G} {ψ : I → Distribution H} {B W D : Set I}
    (h : HasKPPairedTrace U L p q χ ψ B W D) :
    ∃ c : ℂ, c ≠ 0 ∧
      (∀ y : SchwartzBruhat G, Function.support y ⊆ U → HasSum (B.indicator (fun i => χ i y)) (c * p y)) ∧
      (∀ t : SchwartzBruhat H, Function.support t ⊆ L → HasSum (W.indicator (fun i => ψ i t)) (c * q t)) ∧
      ∀ y : SchwartzBruhat G, Function.support y ⊆ U → ∀ t : SchwartzBruhat H, Function.support t ⊆ L →
        HasSum (D.indicator (fun i => χ i y * ψ i t)) (-(c * p y * q t)) := by
  obtain ⟨⟨φ,⟨⟨t,ht,hqt⟩,c,hc,hφ⟩,hs⟩,⟨θ,⟨⟨y,hy,hpy⟩,d,_,hθ⟩,hr⟩⟩ := h
  have he := (hr y).2.2 t ht |>.2
  rw [show (fun i => ψ i t * χ i y) = (fun i => χ i y * ψ i t) from funext fun _ => mul_comm ..] at he
  have eq := neg_injective (((hs t).2.2 y hy).2.unique he)
  rw [hφ t ht,hθ y hy] at eq
  have hcd : c = d := by
    apply mul_right_cancel₀ (mul_ne_zero hpy hqt)
    calc
      _ = p y * (c * q t) := by ring
      _ = q t * (d * p y) := eq
      _ = _ := by ring
  subst d
  refine ⟨c,hc,fun f hf => ?_,fun g hg => ?_,fun f hf g hg => ?_⟩
  · rw [← hθ f hf]; exact (hr f).2.1
  · rw [← hφ g hg]; exact (hs g).2.1
  · rw [show c * p f * q g = p f * (c * q g) by ring,← hφ g hg]
    exact ((hs g).2.2 f hf).2

end Paired

variable {I S : Type} {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → S → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (ρ : ∀ v, Representation ℂ (G v) (V v)) (hρ : ∀ v, IsAdmissible (ρ v))
set_option quotPrecheck false
variable {μ π hπ ρ hρ} {a b w : S} {L : Set (G w)}
local notation "tr" => fun v j => Character.distribution (μ v) (π j v) (hπ j v)
local notation "src" => fun v => Character.distribution (μ v) (ρ v) (hρ v)
local notation "M" => fun v j => Nonempty ((π j v).Equiv (ρ v))
local notation "E" => fun v j k => Nonempty ((π j v).Equiv (π k v))
variable [Fintype S] (hir : ∀ i v, (π i v).IsIrreducible) (hiρ : ∀ v, (ρ v).IsIrreducible)
include hir hiρ

/-- Recover the full second factor as the sum over the actual copies
matching away from `w`. This fixes its normalization on arbitrary tests. -/
theorem kpMixedCancellation {U₀ : Set (G b)} (hab : b ≠ a) (haw : w ≠ a) (hbw : b ≠ w)
    (hn : ¬ ∃ j, ∀ v, (M) v j)
    (hd : ∃ y : SchwartzBruhat (G b), Function.support y ⊆ U₀ ∧ (src) b y ≠ 0)
    (hb : ∀ y : SchwartzBruhat (G b), Function.support y ⊆ U₀ → (src) b y ≠ 0 →
      HasKPTypeComparison μ π hπ ρ hρ a b y)
    (he : ∃ t : SchwartzBruhat (G w), Function.support t ⊆ L ∧ (src) w t ≠ 0)
    (hw : ∀ t : SchwartzBruhat (G w), Function.support t ⊆ L → (src) w t ≠ 0 →
      HasKPTypeComparison μ π hπ ρ hρ a w t) :
    HasKPMixedCancellation U₀ L ((src) b) ((src) w) ((tr) b) ((tr) w)
      {j | ∀ v, v ≠ w → (M) v j}
      {j | (∀ v, v ≠ b → v ≠ w → (M) v j) ∧ ¬ (M) b j ∧ ¬ (M) w j} := by
  obtain ⟨φ,hφ,hpair⟩ := kpDoubleMissSum hir hiρ hab haw hbw hn hd hb he hw
  obtain ⟨g,hg,hg'⟩ := hd
  obtain ⟨u,hu,hu'⟩ := he
  obtain ⟨i,hi,_⟩ := (hw u hu hu').select hir hiρ haw
  obtain ⟨hf,_⟩ := (hb g hg hg').targetRay hir hiρ hab haw hbw hi ⟨u,hu,hu'⟩ hw
  refine ⟨φ,hφ,fun t => ?_⟩
  have eq : Set.indicator {j | ∀ v, v ≠ w → (M) v j} (fun j => (tr) w j t) =
      kpFibreTrace μ π hπ i w t := by
    funext j
    have heq : (∀ v, v ≠ w → (E) v j i) ↔ ∀ v, v ≠ w → (M) v j := by
      constructor
      · intro h v hv
        obtain ⟨e⟩ := h v hv
        obtain ⟨d⟩ := hi v hv
        exact ⟨e.trans d⟩
      intro h v hv
      obtain ⟨e⟩ := h v hv
      obtain ⟨d⟩ := hi v hv
      exact ⟨e.trans d.symm⟩
    simp only [Set.indicator,Set.mem_ofPred_eq,kpFibreTrace,heq]
  rw [eq]
  refine ⟨hf t,?_,fun y hy => ?_⟩
  · have e := (hpair g hg t).2.unique ((hb g hg hg').doubleMiss hir hiρ hab haw hbw hi hn hf t).2
    rw [mul_left_cancel₀ hg' (neg_injective e)]
    exact (summable_of_hasFiniteSupport (hf t)).hasSum
  · have e : Set.indicator {j | (∀ v, v ≠ b → v ≠ w → (M) v j) ∧ ¬ (M) b j ∧ ¬ (M) w j}
        (fun j => (tr) b j y * (tr) w j t) = kpDoubleMissTrace μ π hπ ρ b w y t := by
      funext j
      simp only [Set.indicator,Set.mem_ofPred_eq,kpDoubleMissTrace]
      split_ifs <;> rfl
    rw [e]
    exact hpair y hy t

end Langlands.KazhdanPatterson
