import Langlands.Endoscopy.CoTempered.TableDerivative
import Langlands.Endoscopy.CoTempered.TableDetects
import Langlands.Endoscopy.CoTempered.FirstWitnessStatement
import Langlands.Endoscopy.Classification.LocalAubertCuspidal
import Langlands.Endoscopy.ECR.PacketPowers
import Langlands.Endoscopy.ECR.ReducedTwists

/-! # Jacquet tests at a discrete tempered entry of a packet table -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR ECR.DerivativeRank Packet.BlockProjection
open scoped Classical
universe t v k i g r o w u a

/-- Lemma C.3.1 at multiplicity zero. It suffices to know vanishing on the
transferred stable sum. All the input occurrences have positive weight. -/
theorem first_zero_of_transfer {U I C : Type*} [AddCommGroup C]
    {F : Module.End ℕ (U →₀ ℕ)} (A : StableSubspace F) {s : I ↪ U} {P : PairedPacket I C}
    (hp : packet s P ∈ A.stable) (hz : A.K (A.T ⟨packet s P, hp⟩) = 0) (j : P.Occ) :
    F (Finsupp.single (s (P.label j)) 1) = 0 := by
  let H := A.diagram (s := s) (L := P) (t := s) (M := P) hp hp (Function.Embedding.refl U)
    0 1 _ _ rfl rfl (by simp) (by simpa only [Nat.zero_add, divided_one] using hz)
  simpa only [Nat.zero_add, pow_one] using H.member_above j

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}
    {E : Type u} [Field E] [TopologicalSpace E]
    {L : TableLabels B W} {σ : TableOcc B}
    {D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W}
    {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}

namespace TableJacquetData

/-- The twisted calculation at missing blocks, with a transfer space allowed
to depend on the block being tested. -/
def AbsentTransfer (L : TableLabels B W) (σ : TableOcc B)
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) : Prop :=
  ∀ ρ d, 2 ≤ d → (ρ,d) ∉ σ.param L →
    ∃ (A : StableSubspace.{a} (jac ρ d))
      (hp : packet (tableFiber B (B.P σ.key).group) (B.packet σ.key) ∈ A.stable),
      A.K (A.T ⟨_, hp⟩) = 0

variable {T : LocalFieldData E}
    {attached : W → ∀ n, SmoothRep.{0,u,r} ℂ (GeneralLinear n E) → Prop}
    {C : ClassicalParabolics E (B.Y.group σ.code.1).X}
    (hj : D.Actual jac) (hseg : D.SegAttached T attached) (hatt : D.AttachedRank attached)
    (hadm : TableAdmissible B) (hC : D.LeviMatch σ.code.1 C)


include hj hseg hatt hadm hC in
theorem firstClaim (h : AbsentTransfer L σ jac) :
    C.FirstClaim T ((B.Y.group σ.code.1).model σ.code.2) attached (σ.param L) := by
  intro ρ d hd ho
  by_contra hn
  obtain ⟨A,hp,hz⟩ := h ρ d hd hn
  apply (jac_ne_zero_iff hj hseg hatt hadm σ.code hC ρ d).mpr ho
  exact first_zero_of_transfer A hp hz σ.occ

variable [DecidableEq W]

/-- Inputs of the order-one packet comparison on the two group fibers. -/
structure SimpleComparison (D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W)
    (L : TableLabels B W) (σ : TableOcc B) (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (ρ : W) (d : ℕ) where
  cut : TableShortening L σ ρ d
  group : ∀ M, D.levi (B.P σ.key).group (D.rank ρ) M ≠ none → M = (B.P cut.key).group
  source : Function.Injective (B.packet σ.key).pairing
  target : Function.Bijective (B.packet cut.key).pairing
  independent : B.Independent cut.key
  twist : B.C.kind (B.P cut.key).group = .evenO →
    B.S.TwistComparison (B.packet σ.key) (B.packet cut.key) (cut.matrix jac)
  identity : B.S.SupportedIdentity (B.packet σ.key) (B.packet cut.key) (project cut.row.f)
    (cut.matrix jac)

include hj in
def SimpleComparison.top {ρ : W} {d : ℕ} (H : D.SimpleComparison L σ jac ρ d)
    (code : Function.Injective (TableOcc.code (B := B))) (hm : (σ.param L).count (ρ,d) = 1) :
    (tableSpectrum B L code jac).Top.{w,max o t,max (r+1) g v,i,o,max g (r+1)} σ ρ d := by
  refine H.cut.topOfSupported code jac hj ?_ ?_ H.source H.target H.independent H.twist H.identity
  · rw [hm]
    rintro M ⟨M',h,h'⟩
    change (B.P σ.key).group = M' at h
    subst M'
    exact H.group M h'
  · rw [hm]
    exact fun h => (lt_irrefl 1 h).elim

/-- The parameter calculation for a Jacquet constituent with unitary GL
factor. The residual representation is in a tempered packet of good parity. -/
def UnitarySupport (D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W) (L : TableLabels B W)
    (σ : TableOcc B) (dual : W → W) : Prop :=
  ∀ (ρ : W) (q : TableIrr B) (P : TableLevi B E σ.code.1 q.1 (D.rank ρ)) (hr : 0 < D.rank ρ),
    D.levi σ.code.1 (D.rank ρ) q.1 = some P →
    (P.toClassicalLevi hr).Occurs ((B.Y.group σ.code.1).model σ.code.2) (D.seg ρ 1)
      ((B.Y.group q.1).model q.2) →
    ∃ τ : TableOcc B, τ.code = q ∧ σ.param L = {(ρ,1),(dual ρ,1)} + τ.param L

variable {dual : W → W} (hn : (σ.param L).Nodup)
    (hs : ∀ ρ, (ρ,1) ∈ σ.param L → dual ρ = ρ) (hu : D.UnitarySupport L σ dual)

include hj hatt hn hs hu in
theorem unitary_zero (ρ : W) : jac ρ 1 (Finsupp.single σ.code 1) = 0 := by
  by_contra h
  obtain ⟨q,hq⟩ := Finsupp.ne_iff.mp h
  obtain ⟨P,hP,ho⟩ := D.exists_occurs_of_coeff_pos hj (hatt.pos ρ) (Nat.pos_of_ne_zero hq)
  obtain ⟨τ,_,he⟩ := hu ρ q P (hatt.pos ρ) hP ho
  apply no_unitary_pair hn hs ρ
  rw [he]
  exact le_self_add

variable (bound : ∀ x, C.OccursTwist T ((B.Y.group σ.code.1).model σ.code.2)
      (fun _ _ => True) x → 0 ≤ x)
    (parity : C.GoodParitySupport T ((B.Y.group σ.code.1).model σ.code.2) attached (σ.param L))

include hj hseg hatt hadm hC hn hs hu bound parity in
theorem strict (x : ℝ)
    (hx : C.OccursTwist T ((B.Y.group σ.code.1).model σ.code.2) (fun _ _ => True) x) :
    0 < x := by
  apply (bound x hx).lt_of_ne
  rintro rfl
  obtain ⟨ρ, _, hρ, _⟩ := parity 0 hx
  apply (jac_ne_zero_iff hj hseg hatt hadm σ.code hC ρ 1).mpr _ (unitary_zero hj hatt hn hs hu ρ)
  simpa using hρ

include hj hseg hatt hadm hC hn hs hu bound parity in
/-- Combine the two packet comparisons with the actual Jacquet multiplicities
and the unitary support calculation. -/
theorem tests (code : Function.Injective (TableOcc.code (B := B)))
    (absent : AbsentTransfer L σ jac)
    (simple : ∀ ρ d, 2 ≤ d → (ρ,d) ∈ σ.param L → (σ.param L).count (ρ,d) = 1 →
      Nonempty (D.SimpleComparison L σ jac ρ d)) :
    letI := LocalGroup.isNonarchimedean (B.Y.group σ.code.1)
    (tableSpectrum B L code jac).Tests.{g,r,w,max o t,max (r+1) g v,i,o,max g (r+1),u}
      σ C T attached ((B.Y.group σ.code.1).model σ.code.2) := by
  let := LocalGroup.isNonarchimedean (B.Y.group σ.code.1)
  refine ⟨?_, detectsFirst code hj hseg hatt hadm σ hC,
    strict hj hseg hatt hadm hC hn hs hu bound parity, ?_,
    firstClaim hj hseg hatt hadm hC absent⟩
  · intro ρ d hd hm h1
    obtain ⟨H⟩ := simple ρ d hd hm h1
    exact ⟨H.top hj code h1⟩
  · intro x hx
    obtain ⟨ρ, _, hρ, he⟩ := parity x hx
    exact ⟨ρ, hρ, he⟩

end TableJacquetData
end Langlands.Endoscopy.CoTempered
