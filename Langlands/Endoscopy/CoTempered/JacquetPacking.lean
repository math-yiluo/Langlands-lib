import Langlands.Endoscopy.CoTempered.JacquetPrefix
import Langlands.Endoscopy.CoTempered.JacquetLimits

/-! # Recovering standard data from the realized negative word -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetOccurrence
open Langlands.Endoscopy.Classification Parameter ECR ECR.NegativePacking JacquetSegments JacquetInsertion
open scoped Classical
universe u g r i o w t v k a l h f q j z z₁ z₂

/-- Full or penultimate order at the bottom, followed by `n` singletons. -/
def orders (m n i : ℕ) : ℕ := if i = 0 then m else if i ≤ n then 1 else 0

private theorem nextOrder {m n i : ℕ} (hi : 0 < i) (hn : i ≤ n) : orders m n i = 1 := by
  simp [orders, hi.ne', hn]

private theorem endOrder (m n : ℕ) : orders m n (n+1) = 0 := by simp [orders]

private theorem diagonal (k : ℕ → ℕ) (n : ℕ) : ∀ b ∈ word k n, b.1 = b.2 := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    intro b hb
    rw [word, List.mem_append] at hb
    rcases hb with h | h
    · exact ih b h
    · rw [(List.mem_replicate.mp h).2]

section
variable {G : LocalGroup.{g}} {U : Type j}

/-- Prefix operations with an unspecified remainder. At integral offsets,
embeddings into singleton words admit finite-length extraction models.
Away from the lattice the initial exclusion is a separate input. -/
structure Unpacking (π : G.Irr.{g,r}) (I : SmoothRep.{0,g,z} ℂ G.X)
    (N : ℕ → Module.End ℕ (U →₀ ℕ)) (a b : U) (d m n : ℕ) (R : ℝ → Prop) where
  F : Multiset ℕ → List (ℕ × ℕ) → Prop
  rules : PrefixRules F
  singles : ∀ s, (∀ i ∈ s, i.1 = i.2) → F 0 s →
    Nonempty (JacquetPrefix.{f,q,j} N a d (s.map Prod.fst))
  tail : ∀ i : ℕ, R i → Nonempty (JacquetPrefix.{f,q,j} N b d [i])
  after : ℝ → Multiset ℕ → Prop
  extend : ∀ i : (G.model π).representation.IntertwiningMap I.representation,
    Function.Injective i → ∀ x, 0 ≤ x → R x → after x (negativeSegments id n (orders m n))
  integer : ∀ i : ℕ, ∀ A, after i A → F A [(i,i)]
  move : ∀ x, 0 < x → ∀ (i : ℕ) A, x ≠ (i : ℝ) + 1 → after x (i ::ₘ A) → after x A
  away : ∀ x : ℝ, 0 < x → (∀ i : ℕ, x ≠ i) → ¬ after x 0

end
section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L} {m n : ℕ}
    {L : JacquetRun T C.ρ}

/-- The two integral bounds and the initial vanishing supply the three
exclusions for unpacking the negative string. -/
def residual {G : LocalGroup.{g}} {π : G.Irr.{g,r}} {I : SmoothRep.{0,g,z} ℂ G.X}
    {P : ℝ → Prop} (A : Unpacking.{g,r,f,q,_,z} π I L.N c.inducingClass Z.code C.d m n P)
    (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    (outside : Outside T C.ρ D.occ) (lim : Limits c C L Z m n) :
    Residual π I n (orders m n) P where
  F := A.F
  rules := A.rules
  after := A.after
  extend := A.extend
  integer := A.integer
  move := A.move
  highest := by
    intro j hj H
    obtain ⟨M⟩ := A.singles _ (by
      intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact diagonal _ _ _ h
      · rw [List.mem_singleton.mp h]) H
    apply M.detect C.hd
    rw [List.map_append, JacquetPrefix.append, JacquetPrefix.packed _ _ (m := m) rfl
      (fun i hi hij => nextOrder hi (hij.trans hj)), ordered]
    simp only [List.map_cons, List.map_nil, JacquetPrefix.operators, one_mul, Module.End.mul_apply]
    exact lim.highest j hj
  initial := by
    intro x hx H
    by_cases ht : ∃ i : ℕ, x = i
    · obtain ⟨i,rfl⟩ := ht
      have hi : 0 < i := by exact_mod_cast hx
      obtain ⟨M⟩ := A.singles [(i,i)] (by simp) (A.integer i 0 H)
      exact M.single C.hd (higher L crit act outside (by omega) (by omega))
    · exact A.away x hx (fun i he => ht ⟨i,he⟩) H
  stop := by
    intro H
    obtain ⟨M⟩ := A.tail (n+1) (by simpa only [Nat.cast_add, Nat.cast_one] using H)
    exact M.single C.hd lim.stop

/-- Both branches use the same packing procedure at their own orders. -/
theorem positive (hit : Hit C D Z.occ m n) : 0 < m := by
  rcases hit with ⟨_,rfl,_⟩ | ⟨hB,rfl,_⟩
  · exact Multiset.count_pos.mpr (C.mem _ le_rfl C.dt rfl)
  · exact Nat.sub_pos_of_lt hB.2.2.1

private theorem frontEq (δ : Λ) (d n : ℕ) (hm : 0 < m) :
    (front δ d m n : Multiset (HalfSegment Λ)) = negativeSegments (seg δ d) n (orders m n) := by
  have pos (i : ℕ) (hi : i ≤ n) : 0 < orders m n i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact hm
    · rw [nextOrder h hi]; exact Nat.one_pos
  have hd (i : ℕ) (hi : i < n) : orders m n (i+1) ≤ orders m n i := by
    rw [nextOrder (Nat.succ_pos i) hi]
    exact pos i hi.le
  have H : NegativeStringResult (seg δ d) n (orders m n)
      (negativeSegments (seg δ d) n (orders m n)) 0 () () :=
    ⟨pos, endOrder _ _, hd, rfl, (zero_add _).symm⟩
  rw [H.one_after_first (fun _ hi hn => nextOrder hi hn), zero_add, front, ← Multiset.coe_add]
  rfl

end

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,max g r,i,o,w,t,v,k,h} p T.L}
    {D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,h} c.blocks T.L} {m n : ℕ}
    {L : JacquetRun T C.ρ} {H : LocalGroup.{g}} {τ : H.Irr.{g,max g r}}
    {M : HalfMultisegment Λ} {δ : Λ}

/-- Realizations of the negative inductions and of their comparison with
the positive standard module. The bottom order and string length determine
all orders, the ordered word and the positive front. -/
structure Packing (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (L : JacquetRun T C.ρ)
    (Z : JacquetTarget.{g,max g r,i,o,w,t,v,k,h} p T.L)
    (τ : H.Irr.{g,max g r}) (M : HalfMultisegment Λ) (δ : Λ) (m n : ℕ) where
  A : Family.{g,max g r} c.X.D.inducing.group
  exchange : Transpositions A
  leading : ∀ i t, Nontrivial (A 0 ((i+1,i+1) :: t)) →
    Nonempty (JacquetLeading.{g,max g r,_,o,f,q,_,max g r} L.N c.inducingClass (C.d+2*(i+1))
      c.X.D.inducing (A 0 ((i+1,i+1) :: t)))
  project : Projected c C L Z m n (A 0 (word (orders m n) (n+1)))
  P : ℝ → Prop
  unpack : Unpacking.{g,max g r,f,q,_,max g r}
    (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (A (negativeSegments id n (orders m n)) []) L.N c.inducingClass Z.code C.d m n P
  rest : List (HalfSegment Λ)
  data : (rest : Multiset (HalfSegment Λ)) = M
  compare : Comparison.{g,max g r,max g r,z₁,z₂,l} (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (A (negativeSegments id n (orders m n)) []) (halfLine δ) ((((C.d : ℤ)-1 : ℤ) : ℝ)/2)
    P (front δ C.d m n) rest
  models : ∀ u : List (HalfSegment Λ), (u : Multiset (HalfSegment Λ)) = ↑(front δ C.d m n ++ rest) →
    (halfLine δ).Ordered u → Nonempty (NegativePacking.Realizes S c.X.D.inducing.group H τ compare.C u)
  unique : ∀ (u z : HalfMultisegment Λ) (E E' : LocalGroup.{g})
    (σ : E.Irr.{g,max g r}) (σ' : E'.Irr.{g,max g r}),
    S.IsStandardModule (c.X.D.inducing.packet.label c.X.D.inducing.occ) u σ →
    S.IsStandardModule (c.X.D.inducing.packet.label c.X.D.inducing.occ) z σ' →
    u = z ∧ (⟨E,σ⟩ : Σ H : LocalGroup.{g}, H.Irr.{g,max g r}) = ⟨E',σ'⟩

/-- Assemble the inputs to standard-data recovery before selecting a summand. -/
def Packing.recovery (A : Packing c C L Z τ M δ m n)
    (proj : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v})
    (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    (act' : JacquetHead.Action Z.dual L.U) (hit : Hit C D Z.occ m n)
    (outside : Outside T C.ρ D.occ) (lim : Limits c C L Z m n) :
    JacquetRecovery S (c.X.D.inducing.packet.label c.X.D.inducing.occ) τ M δ C.d m n where
  ord := orders m n
  start := rfl
  next := fun _ hi hn => nextOrder hi hn
  stop := endOrder m n
  D := A.A
  exchange := A.exchange
  maximal := maximal L crit act outside A.A A.leading
  occurs := occurs L proj crit act act' hit A.project
  R := A.P
  residual := residual A.unpack crit act outside lim
  w := front δ C.d m n
  t := A.rest
  compare := A.compare
  front := frontEq _ _ _ (positive hit)
  rest := A.data
  models := A.models
  unique := A.unique

/-- Case (a) uses full lowering through the last singleton. -/
def Packing.recoveryA (A : Packing c C L Z τ M δ C.m ((C.t-C.d)/2))
    (proj : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v})
    (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    (act' : JacquetHead.Action Z.dual L.U) (ha : C.CaseA)
    (hit : T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some Z.occ)
    (outside : Outside T C.ρ D.occ)
    (off : ∀ j, j ≤ (C.t-C.d)/2 → ∀ σ, T.system.ascend C.ρ C.d D.occ j = some σ →
      Outside T C.ρ σ) :
    JacquetRecovery S (c.X.D.inducing.packet.label c.X.D.inducing.occ) τ M δ C.d C.m ((C.t-C.d)/2) :=
  A.recovery proj crit act act' (.inl ⟨ha,rfl,rfl,hit⟩) outside
    (limitsA L crit act act' rfl hit off)

/-- Case (b) uses the predecessor at the bottom and no higher singletons. -/
def Packing.recoveryB (A : Packing c C L Z τ M δ (C.m-1) 0)
    (proj : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v})
    (crit : T.system.Criterion) (odd : T.system.OddRule T.spectrum.prev)
    (act : JacquetHead.Action D.dual L.U) (act' : JacquetHead.Action Z.dual L.U)
    (hb : C.CaseB) (hit : T.spectrum.prev C.ρ C.d D.occ = some Z.occ)
    (outside : Outside T C.ρ D.occ) (off : Outside T C.ρ Z.occ) :
    JacquetRecovery S (c.X.D.inducing.packet.label c.X.D.inducing.occ) τ M δ C.d (C.m-1) 0 :=
  A.recovery proj crit act act' (.inr ⟨hb,rfl,rfl,hit⟩) outside
    (limitsB L crit odd act act' hb hit off)

end Langlands.Endoscopy.CoTempered.JacquetOccurrence
