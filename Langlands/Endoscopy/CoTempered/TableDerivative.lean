import Langlands.Endoscopy.CoTempered.TableJacquet

/-! # Realizing top derivatives on a packet table -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR ECR.DerivativeRank Packet.BlockProjection
open scoped Classical
universe t v k i g r o w u
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}

/-- The fiber of the disjoint union at one classical group. -/
def tableFiber (B : PacketTable.{t,v,k,i,g,r,o} K) (G : B.C.G) : B.S.Irr G ↪ TableIrr B :=
  ⟨fun π => ⟨G, π⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

namespace TableJacquetData
variable {E : Type u} [Field E] [TopologicalSpace E]
    (D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W)

/-- The possible residual groups after a given number of successive cuts of the same rank. -/
def Reaches (ρ : W) (G : B.C.G) : ℕ → B.C.G → Prop
  | 0, H => G = H
  | n+1, H => ∃ M, Reaches ρ G n M ∧ D.levi M (D.rank ρ) H ≠ none

variable {D} {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}

theorem Actual.reaches (h : D.Actual jac) (ρ : W) (d : ℕ) (p : TableIrr B)
    (n : ℕ) (q : TableIrr B) (hne : (jac ρ d ^ n) (Finsupp.single p 1) q ≠ 0) :
    D.Reaches ρ p.1 n q.1 := by
  induction n generalizing q with
  | zero =>
    have : q = p := by
      by_contra hqp
      exact hne (by simp [Finsupp.single_eq_of_ne hqp])
    subst q
    exact rfl
  | succ n ih =>
    let a := (jac ρ d ^ n) (Finsupp.single p 1)
    rw [pow_succ', Module.End.mul_apply] at hne
    change jac ρ d a q ≠ 0 at hne
    rw [← Finsupp.sum_single a, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at hne
    obtain ⟨z, hz, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨z.1, ih z (Finsupp.mem_support_iff.mp hz), ?_⟩
    intro hnone
    have hzq := h ρ d z q
    rw [Count, hnone] at hzq
    apply hn
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, hzq, smul_zero]

/-- For a single cut the support is the only substantive rank condition.
For longer chains the factorial divisibility is a separate hypothesis. -/
theorem Actual.derivativeRank (h : D.Actual jac) {ρ : W} {d n : ℕ} {G H : B.C.G}
    (route : ∀ M, D.Reaches ρ G n M → M = H)
    (div : 1 < n → ∀ π q, n.factorial ∣
      (jac ρ d ^ n) (Finsupp.single (tableFiber B G π) 1) q) :
    DerivativeRank (jac ρ d) n (tableFiber B G) (tableFiber B H) := by
  constructor
  · rintro π ⟨M, τ⟩ hτ
    have hm : M = H := route _ (h.reaches ρ d _ n _ hτ)
    subst M
    exact ⟨τ, rfl⟩
  · intro π q
    by_cases hn : 1 < n
    · exact div hn π q
    interval_cases n <;> simp

end TableJacquetData


/-- The shortened key and its occurrence coordinates on the same table. -/
structure TableShortening (L : TableLabels B W) (σ : TableOcc B) (ρ : W) (d : ℕ) where
  key : Key K
  tempered : key.G.Tempered key.ψ
  good : (B.P key).bad = 0
  row : JordanShortening (B.P σ.key).family (B.P key).family (ρ, d)
  source : ∀ j, L.label σ.key j = row.label j
  target : ∀ j, L.label key j = shortenLabel (ρ,d) (row.label (row.f j))

namespace TableShortening
variable {L : TableLabels B W} {σ : TableOcc B} {ρ : W} {d : ℕ}
    (C : TableShortening L σ ρ d) (code : Function.Injective (TableOcc.code (B := B)))
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))

abbrev smaller (j : (B.packet C.key).Occ) : TableOcc B := ⟨C.key, C.tempered, C.good, j⟩

include code in
theorem simple : (B.packet C.key).MultiplicityFree := by
  intro j j' h
  have he : C.smaller j = C.smaller j' := code (congrArg (tableFiber B (B.P C.key).group) h)
  exact eq_of_heq (TableOcc.mk.inj he).2

theorem source_gen (j : (B.P σ.key).I) :
    σ.gen L (C.row.label j).1 (C.row.label j).2 =
      (B.packet σ.key).pairing σ.occ ((B.P σ.key).family.gen j) := by
  rw [← C.source]
  apply TableOcc.gen_of_label L _ j
  intro a b h
  rw [C.source, C.source] at h
  exact congrArg ((B.packet σ.key).pairing σ.occ)
    ((B.P σ.key).family.gen_eq ((C.row.source a b).mpr h))

theorem target_gen (m : (B.packet C.key).Occ) (j : (B.P C.key).I) :
    let l := shortenLabel (ρ,d) (C.row.label (C.row.f j))
    (C.smaller m).gen L l.1 l.2 = (B.packet C.key).pairing m ((B.P C.key).family.gen j) := by
  dsimp only
  rw [← C.target]
  refine TableOcc.gen_of_label L (z := C.smaller m) ?_ j
  intro a b h
  change L.label C.key a = L.label C.key b at h
  rw [C.target, C.target] at h
  exact congrArg ((B.packet C.key).pairing m)
    ((B.P C.key).family.gen_eq ((C.row.target a b).mpr h))

variable [DecidableEq W]

/-- Use the full number of copies of the block, including when several of them
shorten to a label already present in the target. -/
def top (rank : DerivativeRank (jac ρ d) ((σ.param L).count (ρ,d))
      (tableFiber B (B.P σ.key).group) (tableFiber B (B.P C.key).group))
    (packet : TopPacketDerivative C.row (B.packet σ.key) (B.packet C.key)
      (jac ρ d) ((σ.param L).count (ρ,d)) (tableFiber B (B.P σ.key).group)
      (tableFiber B (B.P C.key).group)) :
    (tableSpectrum B L code jac).Top.{w,max o t,max (r+1) g v,i,o,max g (r+1)} σ ρ d where
  ι := (B.P σ.key).I
  κ := (B.P C.key).I
  P := (B.P σ.key).family
  Q := (B.P C.key).family
  A := C.row
  I := B.S.Irr (B.P σ.key).group
  J := B.S.Irr (B.P C.key).group
  L := B.packet σ.key
  M := B.packet C.key
  s := tableFiber B (B.P σ.key).group
  t := tableFiber B (B.P C.key).group
  occ := σ.occ
  target := C.smaller
  sourceCode := rfl
  targetCode _ := rfl
  sourceParam := congrArg (fun f => Finset.univ.val.map f) (funext C.source)
  targetParam _ := congrArg (fun f => Finset.univ.val.map f) (funext C.target)
  sourceGen := C.source_gen
  targetGen := C.target_gen
  rank := rank
  packet := packet

/-- The divided coefficient matrix for the two indicated groups. -/
abbrev matrix := coeff (jac ρ d) ((σ.param L).count (ρ,d)) (tableFiber B (B.P σ.key).group)
  (tableFiber B (B.P C.key).group)

/-- Realize the top derivative using a supported character identity. The
additional determinant comparison is needed only for an even orthogonal target. -/
def topOfSupported {E : Type u} [Field E] [TopologicalSpace E]
    {D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W} (h : D.Actual jac)
    (route : ∀ M, D.Reaches ρ (B.P σ.key).group ((σ.param L).count (ρ,d)) M →
      M = (B.P C.key).group)
    (div : 1 < (σ.param L).count (ρ,d) → ∀ π q, ((σ.param L).count (ρ,d)).factorial ∣
      (jac ρ d ^ (σ.param L).count (ρ,d)) (Finsupp.single (tableFiber B (B.P σ.key).group π) 1) q)
    (hl : Function.Injective (B.packet σ.key).pairing)
    (hm : Function.Bijective (B.packet C.key).pairing) (hi : B.Independent C.key)
    (ht : B.C.kind (B.P C.key).group = .evenO →
      B.S.TwistComparison (B.packet σ.key) (B.packet C.key) (C.matrix jac))
    (hd : B.S.SupportedIdentity (B.packet σ.key) (B.packet C.key) (project C.row.f)
      (C.matrix jac)) :
    (tableSpectrum B L code jac).Top.{w,max o t,max (r+1) g v,i,o,max g (r+1)} σ ρ d :=
  C.top code jac (h.derivativeRank route div)
    (TopPacketDerivative.of_supported hl hm (C.simple code) hi ht hd)

end TableShortening
end Langlands.Endoscopy.CoTempered
