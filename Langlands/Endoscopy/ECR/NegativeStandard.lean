import Langlands.Endoscopy.ECR.NegativeExchange
import Langlands.Endoscopy.ECR.NegativeUnpacking
import Langlands.Endoscopy.ECR.NegativeOrder

/-! # Standard data from the negative derivative string -/

noncomputable section
namespace Langlands.Endoscopy.ECR.NegativePacking
open SmoothRep Langlands.Endoscopy.Classification Multiset
universe g r s v w d

variable {G : LocalGroup.{g}} {π : G.Irr.{g,r}} {k : ℕ → ℕ} {n : ℕ}
  {N : SmoothRep.{0,g,s} ℂ G.X}

/-- `R t` detects the derivative of the residual representation at `-(x+t)`.
`after t A` permits an unspecified tail after the nested factors indexed by `A`
and one further singleton. `initial` expresses maximality of `x` and `highest`
expresses the multiplicity bounds on the successive prefixes. -/
structure Residual (π : G.Irr.{g,r}) (N : SmoothRep.{0,g,s} ℂ G.X)
    (n : ℕ) (k : ℕ → ℕ) (R : ℝ → Prop) where
  F : Multiset ℕ → List (ℕ × ℕ) → Prop
  rules : PrefixRules F
  highest : ∀ j, j ≤ n → ¬ F 0 (word k (j+1) ++ [(j,j)])
  after : ℝ → Multiset ℕ → Prop
  extend : ∀ i : (G.model π).representation.IntertwiningMap N.representation,
    Function.Injective i → ∀ t, 0 ≤ t → R t → after t (negativeSegments id n k)
  integer : ∀ j : ℕ, ∀ A, after j A → F A [(j,j)]
  move : ∀ t, 0 < t → ∀ (z : ℕ) A, t ≠ (z : ℝ) + 1 → after t (z ::ₘ A) → after t A
  initial : ∀ t, 0 < t → ¬ after t 0
  stop : ¬ R ((n : ℝ) + 1)

variable {R : ℝ → Prop}

/-- This includes offsets off the integral lattice, even between two
successive derivatives. Only the immediate successor requires `stop`. -/
theorem Residual.reduced (A : Residual π N n k R) (hs : k (n+1) = 0)
    (hd : ∀ j, j < n → k (j+1) ≤ k j)
    (i : (G.model π).representation.IntertwiningMap N.representation)
    (hi : Function.Injective i) (t : ℝ) (ht : 0 ≤ t) : ¬ R t := by
  intro hr
  have h := A.extend i hi t ht hr
  have neq (j : ℕ) (hj : j ≤ n) : t ≠ (j : ℝ) := by
    rintro rfl
    exact noExtra A.rules hs hd A.highest j hj (A.integer j _ h)
  have hp : 0 < t := lt_of_le_of_ne ht (by simpa using (neq 0 (Nat.zero_le n)).symm)
  refine noDistant (B := A.after t) (A.initial t hp) ?_ h
  intro z B hz
  apply A.move t hp z B
  rcases hz.eq_or_lt with rfl | hz
  · exact fun he => A.stop (he ▸ hr)
  · simpa using neq (z+1) hz

variable {Δ : Type d} {L : Line Δ} {x : ℝ} {t w : List Δ}

/-- Detecting the leftmost segment in the opposite induction suffices for
excluding every residual segment starting at or above `x` on this line. -/
theorem smallStarts {P : List Δ → Prop} (hP : L.Exchanges P)
    (ht : L.Ordered t) (hp : P t)
    (head : ∀ b l, L.same b → x ≤ L.lo b → P (b :: l) → R (L.lo b - x))
    (hr : ∀ u, 0 ≤ u → ¬ R u) : ∀ b ∈ t, L.same b → L.lo b < x := by
  intro a ha hs
  by_contra! he
  obtain ⟨b,l,hb,hle,hl⟩ := Line.first hP ht hp ha hs
  have hx := he.trans hle
  exact hr _ (sub_nonneg.mpr hx) (head b l hb hx hl)

/-- The surjection from the positive induction, prior to taking the residual
standard module. No standard order or simple head is required at this step. -/
def Onto (π : G.Irr.{g,r}) (Y : SmoothRep.{0,g,v} ℂ G.X) : Prop :=
  ∃ q : Y.representation.IntertwiningMap (G.model π).representation, Function.Surjective q

theorem onto_of_dual {Y : SmoothRep.{0,g,v} ℂ G.X} (θ : G.X ≃ₜ* G.X)
    (a : (twistedDual θ (G.model π)).Equiv (G.model π).representation)
    (e : Y.representation.Equiv (twistedDual θ N))
    (i : (G.model π).representation.IntertwiningMap N.representation)
    (hi : Function.Injective i) : Onto π Y := by
  have hs := contragredientMap_surjective_of_injective_of_compact_cofinal
    (Renard.CompactRepresentation.HermitianProof.compactOpenCofinal G.X)
    (G.model π).isSmooth N.isSmooth i hi
  exact ⟨a.toIntertwiningMap.comp ((pullbackMap θ (contragredientMap i)).comp e.toIntertwiningMap),
    a.surjective.comp (hs.comp e.surjective)⟩

/-- A segment of the string has one of its prescribed endpoints. -/
theorem segment_mem {seg : ℕ → Δ} {a : Δ} (h : a ∈ negativeSegments seg n k) :
    ∃ j, j ≤ n ∧ a = seg j := by
  unfold negativeSegments at h
  induction n with
  | zero =>
    rw [shorterSegments_succ, show shorterSegments seg 0 k = 0 by simp [shorterSegments],
      zero_add] at h
    exact ⟨0, le_rfl, (mem_replicate.mp h).2⟩
  | succ n ih =>
    rw [shorterSegments_succ] at h
    rcases mem_add.mp h with h | h
    · obtain ⟨j,hj,he⟩ := ih h
      exact ⟨j, Nat.le_succ_of_le hj, he⟩
    · exact ⟨n+1, le_rfl, (mem_replicate.mp h).2⟩

/-- Opposite embedding and positive induction data. `P` tests an opposite
embedding of the residual irreducible. `Y` is the positive induction with
that irreducible as tail. `C l` uses the tempered tail instead. -/
structure Comparison (π : G.Irr.{g,r}) (N : SmoothRep.{0,g,s} ℂ G.X)
    (L : Line Δ) (x : ℝ) (R : ℝ → Prop) (w t : List Δ) where
  P : List Δ → Prop
  ordered : L.Ordered t
  embeds : P t
  opposite : L.Exchanges P
  head : ∀ b l, L.same b → x ≤ L.lo b → P (b :: l) → R (L.lo b - x)
  θ : G.X ≃ₜ* G.X
  fixed : (twistedDual θ (G.model π)).Equiv (G.model π).representation
  Y : SmoothRep.{0,g,v} ℂ G.X
  exchange : Y.representation.Equiv (twistedDual θ N)
  C : List Δ → SmoothRep.{0,g,w} ℂ G.X
  induce : (C (w ++ t)).representation.IntertwiningMap Y.representation
  surj : Function.Surjective induce
  positive : L.Exchanges (fun l => Onto π (C l))

/-- The quotient of the ordered product is obtained by composing the
induced surjection with the transported transpose, then sorting. -/
theorem Comparison.orderedQuotient (B : Comparison π N L x R w t)
    (hw : ∀ a ∈ w, L.same a ∧ L.lo a = x) (hr : ∀ u, 0 ≤ u → ¬ R u)
    (i : (G.model π).representation.IntertwiningMap N.representation)
    (hi : Function.Injective i) :
    ∃ l : List Δ, (l : Multiset Δ) = ↑(w ++ t) ∧ L.Ordered l ∧ Onto π (B.C l) := by
  have ht := smallStarts B.opposite B.ordered B.embeds B.head hr
  obtain ⟨q,hq⟩ := onto_of_dual B.θ B.fixed B.exchange i hi
  exact Line.order B.positive B.ordered hw ht [] ⟨q.comp B.induce, hq.comp B.surj⟩

variable {D : Family.{g,s} G} {seg : ℕ → Δ} {T : Type*}
  {τ τ' : T} {m m' : Multiset Δ}

/-- Recover the multiplicities and both pieces of standard data. The last
hypothesis is uniqueness for ordered quotients of the positive induction
with tempered tail `τ'`. -/
theorem recover (H : Transpositions D) (hk : ∀ j, j ≤ n → 0 < k j) (hs : k (n+1) = 0)
    (hx : ∀ i l, ¬ Occurs π (D 0 ((i+1,i+1) :: l)))
    (h : Occurs π (D 0 (word k (n+1))))
    (A : Residual π (D (negativeSegments id n k) []) n k R)
    (B : Comparison π (D (negativeSegments id n k) []) L x R w t)
    (hw : (w : Multiset Δ) = negativeSegments seg n k) (ht : (t : Multiset Δ) = m')
    (hseg : ∀ j, j ≤ n → L.same (seg j) ∧ L.lo (seg j) = x)
    (unique : ∀ l : List Δ, (l : Multiset Δ) = ↑(w ++ t) → L.Ordered l → Onto π (B.C l) →
      m = ↑l ∧ τ = τ') : NegativeStringResult seg n k m m' τ τ' := by
  obtain ⟨hd,i,hi⟩ := H.embedding hs hx h
  have hr := A.reduced hs hd i hi
  have hw' (a) (ha : a ∈ w) : L.same a ∧ L.lo a = x := by
    obtain ⟨j,hj,rfl⟩ := segment_mem (show a ∈ negativeSegments seg n k by
      rw [← hw]; exact mem_coe.mpr ha)
    exact hseg j hj
  obtain ⟨l,he,hl,hq⟩ := B.orderedQuotient hw' hr i hi
  obtain ⟨hm,hτ⟩ := unique l he hl hq
  exact ⟨hk, hs, hd, hτ, by rw [hm, he, ← coe_add, ht, hw, Multiset.add_comm]⟩

end Langlands.Endoscopy.ECR.NegativePacking
