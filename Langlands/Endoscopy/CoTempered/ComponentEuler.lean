import Langlands.Group.RelativeWeylJacquetWeighted
import Langlands.Group.RelativeWeylSignedSum
import Langlands.Representation.Aubert.Twisted.IndexTwoCharacter
import Langlands.Representation.Aubert.Twisted.TerminalFunctor
import Langlands.Endoscopy.CoTempered.ComponentTrace
import Langlands.BaseChange.PseudoCoefficient
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Twisted Euler sums for induction and the sign of the comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Group.RelativeWeylIndexing
open Langlands.Aubert.General BaseChange MeasureTheory HarmonicAnalysis
open Classical
universe u w g r v g' r' v' i i'

section Orbits
variable {ι : Type i} [LinearOrder ι] {a : Equiv.Perm ι}
    {B : Type u} [Fintype B] (e : B ≃ {i // i ≤ a i})

/-- Indices of the retained orbits, in the simple-root indexing of the
folded system. The complex indexes a term by the roots removed. -/
def retained (s : Finset ι) : Finset B := Finset.univ.filter fun b => (e b).val ∉ s

theorem mem_retained (s : Finset ι) (b : B) : b ∈ retained e s ↔ (e b).val ∉ s := by
  simp [retained]

theorem count (s : Finset ι) : orbitCount a s + (retained e s).card = Fintype.card B := by
  have h : orbitCount a s = (Finset.univ.filter fun b : B => (e b).val ∈ s).card := by
    symm
    refine Finset.card_bij (fun b _ => (e b).val) ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, (e b).property⟩
    · intro x _ y _ hxy
      exact e.injective (Subtype.ext hxy)
    · intro i hi
      obtain ⟨his, hle⟩ := Finset.mem_filter.mp hi
      refine ⟨e.symm ⟨i, hle⟩, ?_, ?_⟩
      · simpa using his
      · simp
  rw [h, retained, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private def representative (ha : Function.Involutive a) (i : ι) : {i // i ≤ a i} :=
  ⟨min i (a i), by
    rcases le_total i (a i) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h, ha i]⟩

private theorem rep_mem (ha : Function.Involutive a) {s : Finset ι}
    (hs : s.map a.toEmbedding = s) (i : ι) : (representative ha i).val ∈ s ↔ i ∈ s := by
  change min i (a i) ∈ s ↔ i ∈ s
  rcases le_total i (a i) with h | h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have hmem (j : ι) (hj : j ∈ s) : a j ∈ s := by
    rw [← hs]
    exact Finset.mem_map_of_mem _ hj
  exact ⟨fun hi => ha i ▸ hmem (a i) hi, hmem i⟩

variable [Fintype ι]

/-- Reindex the stable subsets by retained simple roots of the folded system. -/
theorem sum_retained (ha : Function.Involutive a) (F : Finset B → ℂ) :
    ∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map a.toEmbedding = s),
      F (retained e s) = ∑ I : Finset B, F I := by
  refine Finset.sum_bij (fun s _ => retained e s) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro s hs t ht he
    ext i
    have h := Finset.ext_iff.mp he (e.symm (representative ha i))
    simpa only [mem_retained, e.apply_symm_apply, rep_mem ha (Finset.mem_filter.mp hs).2,
      rep_mem ha (Finset.mem_filter.mp ht).2, not_iff_not] using h
  · intro I _
    let s := Finset.univ.filter fun i => e.symm (representative ha i) ∉ I
    have stable (i : ι) : a i ∈ s ↔ i ∈ s := by
      have hr : representative ha (a i) = representative ha i := by
        apply Subtype.ext
        change min (a i) (a (a i)) = min i (a i)
        rw [ha i, min_comm]
      simp [s, hr]
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · ext i
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
        exact (stable j).mpr hj
      · exact fun hi => Finset.mem_map.mpr ⟨a i, (stable i).mpr hi, ha i⟩
    · ext b
      have hr : representative ha (e b).val = e b :=
        Subtype.ext (min_eq_left (e b).property)
      simp [mem_retained, s, hr]

variable {W : Type w} [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Cancellation after folding. The weight may depend on the minimal
representative and its simple intersection with the inducing Levi. -/
theorem folded_sum (ha : Function.Involutive a) (J : Finset B) (F : W → Finset B → ℂ) :
    (∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map a.toEmbedding = s),
      (-1 : ℂ) ^ orbitCount a s *
        ∑ w ∈ minimalReps cs J (retained e s), F w (simpleImage cs w (retained e s) ∩ J)) =
      (-1 : ℂ) ^ Fintype.card B *
        ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card * F (longestRep cs J) I := by
  have h := jacquet_weighted_sum cs J F
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [← h, Finset.mul_sum, ← sum_retained e ha]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, ← count e s, pow_add, mul_assoc ((-1 : ℂ) ^ orbitCount a s),
    ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

omit [Fintype ι] in
/-- Removing the orbit sign of the terminal shift leaves the orientation
of the removed set. -/
theorem sign_shift (ha : Function.Involutive a) (p : Finset ι)
    (hp : p.map a.toEmbedding = p) (d : ℕ) :
    (-1 : ℂ) ^ Fintype.card B * (-1 : ℂ) ^ (retained e p).card * (-1 : ℂ) ^ d =
      (-1 : ℂ) ^ (p.card + d) * orientationSign a p := by
  rw [pow_add, mul_right_comm ((-1 : ℂ) ^ p.card), neg_one_pow_card_mul_orientationSign a ha p hp,
    ← count e p, pow_add, mul_assoc ((-1 : ℂ) ^ orbitCount a p)
      ((-1 : ℂ) ^ (retained e p).card), ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

variable {ι' : Type i'} [LinearOrder ι'] [Fintype ι'] {a' : Equiv.Perm ι'}

omit [Fintype B] in
/-- Express the surviving sum using removed roots of the Levi. -/
theorem levi_sum (J : Finset B) (e' : J ≃ {i // i ≤ a' i}) (ha' : Function.Involutive a')
    (F : Finset B → ℂ) :
    (∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card * F I) = (-1 : ℂ) ^ J.card *
      ∑ t ∈ Finset.univ.filter (fun t : Finset ι' => t.map a'.toEmbedding = t),
        (-1 : ℂ) ^ orbitCount a' t *
          F ((retained e' t).map (Function.Embedding.subtype (· ∈ J))) := by
  have h := sum_powerset_eq_sum_subtype J F
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [h, ← sum_retained e' ha', Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hc := count e' t
  rw [Fintype.card_coe] at hc
  rw [← mul_assoc, ← hc, pow_add, mul_right_comm ((-1 : ℂ) ^ orbitCount a' t),
    ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

end Orbits

section Terminal
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] {K : Subgroup G} [LocallyCompactSpace K]
    [NonarchimedeanGroup K] [MeasurableSpace K] [BorelSpace K]
    {D : IndexTwo K} {ι : Type i} [Fintype ι] [LinearOrder ι]
    (C : IndexTwo.TerminalData D ι) (A : SmoothRep.{0,g,max g r} ℂ G) (m : ℕ)
    (μ : Measure K) [μ.IsHaarMeasure]

local notation "R" => SmoothRep.restrictSubgroup K A

/-- Exactness and admissibility hypotheses for the signed terminal character. -/
structure ExactTerminal : Prop where
  degrees : ∀ k, IsAdmissible (Complex.degreeRepresentation C.P C.M C.U C.dec C.closed R k)
  exact_below : ∀ k < m,
    LinearMap.ker (Complex.differential C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono R k).toLinearMap =
      Complex.boundary C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono R k
  vanish : ∀ s : Finset ι, m < s.card →
    Subsingleton (Complex.Term C.P C.M C.U C.dec C.closed R s)
  terminal : IsAdmissible ((C.connected m).obj R).representation

/-- Natural twisted trace of a term of the complex, before the orientation sign. -/
def term (E : ExactTerminal C A m) (s : Finset ι) (f : SchwartzBruhat K) : ℂ :=
  naturalTrace C.dec C.closed μ C.action (A.representation D.ε) (C.component A) E.degrees s f

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}

set_option maxHeartbeats 1200000 in
/-- The Euler formula in any realization of the full terminal object. -/
theorem terminal_trace (E : ExactTerminal C A m) (q : σ.Equiv (C.fullObj m A).representation) :
    ∃ h : IsAdmissible (σ.comp K.subtype), ∀ f : SchwartzBruhat K,
      ∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map C.action.a.toEmbedding = s),
        (-1 : ℂ) ^ orbitCount C.action.a s * term C A m μ E s f =
      (-1 : ℂ) ^ m * twistedDistribution μ (σ.comp K.subtype) h (σ D.ε) f := by
  have hk (k : K) (v : V) : q (σ k v) = ((C.connected m).obj R).representation k (q v) :=
    (Representation.IntertwiningMap.isIntertwining _ _ q.toIntertwiningMap k v).trans
      (C.full_mem m A k (q v))
  have he (v : V) : q (σ D.ε v) = C.outside m A (q v) :=
    (Representation.IntertwiningMap.isIntertwining _ _ q.toIntertwiningMap D.ε v).trans
      (terminalExtension_epsilon D C.dec C.closed C.unimod C.anti C.mono C.action C.conj
        C.square R _ (C.component A) (D.epsilon_epsilon A.representation) m (q v))
  let e : Representation.Equiv (σ.comp K.subtype) ((C.connected m).obj R).representation :=
    Representation.Equiv.mk q.toLinearEquiv fun k => LinearMap.ext (hk k)
  have h := isAdmissible_of_equiv e.symm E.terminal
  refine ⟨h, fun f => ?_⟩
  rw [twistedDistribution_eq_of_equivariant μ _ h _ E.terminal _ (C.outside m A)
    q.toLinearEquiv hk he]
  exact outer_identity C.dec C.closed C.unimod C.anti C.mono R μ C.action C.square
    (A.representation D.ε) (C.component A) E.degrees m E.exact_below E.vanish E.terminal f

variable {G' : Type g'} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {K' : Subgroup G'}
    [LocallyCompactSpace K'] [NonarchimedeanGroup K'] [T2Space G']
    [TotallyDisconnectedSpace G'] [MeasurableSpace K'] [BorelSpace K']
    {D' : IndexTwo K'} {ι' : Type i'} [Fintype ι'] [LinearOrder ι']
    (L : IndexTwo.TerminalData D' ι') (A' : SmoothRep.{0,g',max g' r'} ℂ G') (d : ℕ)
    (ν : Measure K') [ν.IsHaarMeasure]
    {B : Type u} [Fintype B] (e : B ≃ {i // i ≤ C.action.a i})
    (p : Finset ι) (e' : retained e p ≃ {i // i ≤ L.action.a i})
    {W : Type w} [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {U : Type v'} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G U)

local notation "J" => retained e p
local notation "R'" => SmoothRep.restrictSubgroup K' A'

/-- Termwise hypotheses for the geometric lemma. For each test, use a common
weight for a minimal representative and its intersection with the inducing
Levi. On the longest representative the weights are the Levi terms evaluated
at a constant term of the test. The last equality compares the coefficient
extension with that used in the target induction. -/
def Expansion (E : ExactTerminal C A (p.card + d)) (E' : ExactTerminal L A' d)
    (b : IsAdmissible (ρ.comp K.subtype)) (γ : ℂ) : Prop :=
  ∀ f : SchwartzBruhat K, ∃ (f' : SchwartzBruhat K') (F : W → Finset B → ℂ),
    (∀ s : Finset ι, s.map C.action.a.toEmbedding = s →
      term C A (p.card + d) μ E s f = ∑ w ∈ minimalReps cs J (retained e s),
        F w (simpleImage cs w (retained e s) ∩ J)) ∧
    (∀ t : Finset ι', t.map L.action.a.toEmbedding = t →
      F (longestRep cs J) ((retained e' t).map (Function.Embedding.subtype (· ∈ J))) =
        term L A' d ν E' t f') ∧
    twistedDistribution ν ((L.connected d).obj R').representation E'.terminal (L.outside d A') f' =
      γ * twistedDistribution μ (ρ.comp K.subtype) b (ρ D.ε) f

set_option maxHeartbeats 2000000 in
/-- The total scalar in the twisted trace comparison is the orientation
of the cut times the discrepancy of coefficient extensions. -/
theorem trace_of_expansion (hp : p.map C.action.a.toEmbedding = p)
    (E : ExactTerminal C A (p.card + d)) (E' : ExactTerminal L A' d)
    (q : σ.Equiv (C.fullObj (p.card + d) A).representation)
    (b : IsAdmissible (ρ.comp K.subtype)) (γ : ℂ)
    (expan : Expansion C A μ L A' d ν e p e' cs ρ E E' b γ) :
    ComponentFamily.TraceAgreement D μ σ ρ (orientationSign C.action.a p * γ) := by
  obtain ⟨h, htrace⟩ := terminal_trace C A (p.card + d) μ E q
  refine ⟨h, b, ?_⟩
  ext f
  obtain ⟨f', F, hG, hL, hρ⟩ := expan f
  have hl : (∑ t ∈ Finset.univ.filter (fun t : Finset ι' => t.map L.action.a.toEmbedding = t),
      (-1 : ℂ) ^ orbitCount L.action.a t * term L A' d ν E' t f') =
      (-1 : ℂ) ^ d * (γ * twistedDistribution μ (ρ.comp K.subtype) b (ρ D.ε) f) := by
    rw [← hρ]
    exact outer_identity L.dec L.closed L.unimod L.anti L.mono R' ν L.action L.square
      (A'.representation D'.ε) (L.component A') E'.degrees d E'.exact_below E'.vanish E'.terminal f'
  change twistedDistribution μ (σ.comp K.subtype) h (σ D.ε) f =
    (orientationSign C.action.a p * γ) * twistedDistribution μ (ρ.comp K.subtype) b (ρ D.ε) f
  apply mul_left_cancel₀ (pow_ne_zero (p.card + d) (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
  rw [← htrace f]
  calc
    _ = ∑ s ∈ Finset.univ.filter (fun s : Finset ι => s.map C.action.a.toEmbedding = s),
        (-1 : ℂ) ^ orbitCount C.action.a s *
          ∑ w ∈ minimalReps cs J (retained e s), F w (simpleImage cs w (retained e s) ∩ J) :=
      Finset.sum_congr rfl fun s hs => congrArg _ (hG s (Finset.mem_filter.mp hs).2)
    _ = (-1 : ℂ) ^ Fintype.card B * ((-1 : ℂ) ^ (J).card *
        ∑ t ∈ Finset.univ.filter (fun t : Finset ι' => t.map L.action.a.toEmbedding = t),
          (-1 : ℂ) ^ orbitCount L.action.a t * term L A' d ν E' t f') := by
      rw [folded_sum e cs C.square J F, levi_sum J e' L.square]
      congr 1
      congr 1
      exact Finset.sum_congr rfl fun t ht => congrArg _ (hL t (Finset.mem_filter.mp ht).2)
    _ = _ := by
      rw [hl, ← mul_assoc, ← mul_assoc, sign_shift e C.square p hp d]
      ring

end Terminal
end Langlands.Endoscopy.CoTempered.ComponentEuler
