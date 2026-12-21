import Langlands.Endoscopy.CoTempered.JacquetRun
import Langlands.Endoscopy.CoTempered.JacquetTarget
import Langlands.Endoscopy.CoTempered.JacquetProjection
import Langlands.Endoscopy.CoTempered.JacquetWord
import Langlands.Endoscopy.CoTempered.TableJacquet

/-! # The ordered embedding before selection of a smaller summand -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR.NegativePacking
open scoped Classical
universe u g r i o w t v k a l h
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {W : Type w} [dec : DecidableEq W]

section
variable {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}

/-- The smaller inducing class is defined as soon as the residual row is assigned. -/
abbrev JacquetTarget.code (Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L) : TableIrr B :=
  ⟨(B.P p.residual).group,(B.packet p.residual).label Z.inducing⟩

namespace JacquetOccurrence
variable {ρ : W} (L : JacquetRun T ρ)

/-- The two ways of writing the ordered product agree, with the initial power on the right. -/
theorem ordered (d m n : ℕ) : JacquetWord.applyWord L.N d m n = L.string d m n := by
  unfold JacquetWord.applyWord
  induction n with
  | zero => rw [MixedTail.rise, one_mul, JacquetRun.string]
  | succ n ih => rw [MixedTail.rise, mul_assoc, ih, JacquetRun.string]

private theorem above {φ : Multiset (W × ℕ)} {d e : ℕ} (he : d < e) :
    (lowerBlocks ρ d φ).count (ρ,e) = φ.count (ρ,e) := by
  have h₁ : (ρ,e) ≠ (ρ,d) := pair_ne (by omega)
  cases Subsingleton.elim (Classical.typeDecidableEq W) dec
  rw [lowerBlocks, Multiset.count_add, Multiset.count_filter, ite_eq_left h₁]
  split <;> simp [Multiset.count_replicate, show d-2 ≠ e by omega]

private theorem power {σ τ : TableOcc B} {d m : ℕ} (hd : 2 ≤ d)
    (hit : T.spectrum.single ρ d σ m = some τ) :
    (L.N d ^ m) (Finsupp.single (L.U.symm σ.code) 1) =
      Finsupp.single (L.U.symm τ.code) m.factorial :=
  ((L.commute d hd).symm.power_single_iff m _ _ _).mp
    ((T.spectrum.single_eq_some_iff ρ d σ m τ).mp hit)

/-- Above the last length already visited, all counts are unchanged. This
allows the singleton derivative at every further step of the ascent. -/
theorem ascend (crit : T.system.Criterion) {σ τ : TableOcc B} {d m n : ℕ}
    (hd : 2 ≤ d) (hm : (TableOcc.param T.L σ).count (ρ,d) = m) (hp : 0 < m)
    (hs : ∀ j, 0 < j → j ≤ n → (TableOcc.param T.L σ).count (ρ,d+2*j) = 1)
    (hit : T.system.ascend ρ d σ n = some τ) :
    L.string d m n (Finsupp.single (L.U.symm σ.code) 1) =
      Finsupp.single (L.U.symm τ.code) m.factorial ∧
    ∀ e, d+2*n < e → (TableOcc.param T.L τ).count (ρ,e) = (TableOcc.param T.L σ).count (ρ,e) := by
  induction n generalizing τ with
  | zero =>
    change T.system.deriv ρ d σ = some τ at hit
    constructor
    · rw [JacquetRun.string, ← hm]
      exact power L hd hit
    · intro e he
      have mem : (ρ,d) ∈ TableOcc.param T.L σ := Multiset.count_pos.mp (hm.symm ▸ hp)
      have eq : TableOcc.param T.L τ = lowerBlocks ρ d (TableOcc.param T.L σ) :=
        crit.param_deriv _ _ _ _ hd mem hit
      rw [eq, above (show d < e by omega)]
  | succ n ih =>
    change (T.system.ascend ρ d σ n).bind (T.system.deriv ρ (d+2*(n+1))) = some τ at hit
    obtain ⟨υ,hυ,hτ⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨first,counts⟩ := ih (fun j hj hi => hs j hj (by omega)) hυ
    have one : (TableOcc.param T.L υ).count (ρ,d+2*(n+1)) = 1 :=
      (counts _ (by omega)).trans (hs _ (by omega) le_rfl)
    have bound : 2 ≤ d+2*(n+1) := by omega
    constructor
    · change T.spectrum.single ρ _ υ ((TableOcc.param T.L υ).count (ρ,d+2*(n+1))) = some τ at hτ
      rw [one] at hτ
      have step := power L bound hτ
      rw [pow_one, Nat.factorial_one] at step
      rw [JacquetRun.string, Module.End.mul_apply, first, ← Finsupp.smul_single_one,
        map_smul, step, Finsupp.smul_single_one]
    · intro e he
      have mem : (ρ,d+2*(n+1)) ∈ TableOcc.param T.L υ := Multiset.count_pos.mp (by omega)
      have eq : TableOcc.param T.L τ = lowerBlocks ρ (d+2*(n+1)) (TableOcc.param T.L υ) :=
        crit.param_deriv _ _ _ _ bound mem hτ
      rw [eq, above he, counts e (by omega)]

variable (L : JacquetRun T C.ρ)

/-- A successful derivative at one of the two prescribed orders. -/
def Hit (C : StarChain c.X.φ₀ c.X.p₀) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (τ : TableOcc B) (m n : ℕ) : Prop :=
  (C.CaseA ∧ m = C.m ∧ n = (C.t-C.d)/2 ∧ T.system.ascend C.ρ C.d D.occ n = some τ) ∨
  (C.CaseB ∧ m = C.m-1 ∧ n = 0 ∧ T.spectrum.prev C.ρ C.d D.occ = some τ)

theorem inducing (act : JacquetHead.Action D.dual L.U) :
    L.U.symm D.occ.code = c.inducingClass := by
  have he : L.U.symm D.occ.code =
      ⟨(B.P c.pres.residual).group,(B.packet c.pres.residual).label c.T.inducingOcc⟩ :=
    JacquetHead.preimage act D.assigned c.T.inducingOcc
  rw [he, c.mark.inducing]
  rfl

theorem target (act : JacquetHead.Action Z.dual L.U) : L.U.symm Z.occ.code = Z.code := by
  have eq := JacquetHead.preimage act Z.assigned Z.inducing
  have code : Z.occ.code = (⟨(B.P Z.row.swap.original).group,
      (B.packet Z.row.swap.original).label (Z.assigned.choose.symm Z.inducing)⟩ : TableIrr B) :=
    congrArg (fun i => (⟨(B.P Z.row.swap.original).group,
      (B.packet Z.row.swap.original).label i⟩ : TableIrr B))
        (Z.assigned.choose.symm_apply_apply Z.c).symm
  exact (congrArg L.U.symm code).trans eq

/-- On the negative side the entire product is supported on the assigned
inducing member, with multiplicity the factorial of the initial order. -/
theorem coefficient (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    (act' : JacquetHead.Action Z.dual L.U) {m n : ℕ} (hit : Hit C D Z.occ m n) :
    L.string C.d m n (Finsupp.single c.inducingClass 1) = Finsupp.single Z.code m.factorial := by
  rw [← inducing L act, ← target L act']
  have count : (TableOcc.param T.L D.occ).count (C.ρ,C.d) = C.m := by rw [D.param]; rfl
  rcases hit with ⟨_,rfl,rfl,ha⟩ | ⟨_,rfl,rfl,hb⟩
  · have hp : 0 < C.m := Multiset.count_pos.mpr (C.mem _ le_rfl C.dt rfl)
    refine (ascend L crit C.hd count hp ?_ ha).1
    intro j hj hle
    rw [D.param]
    have := C.dt
    exact C.single _ (by omega) (by omega) (by omega)
  · rw [JacquetRun.string, ← count]
    exact power L C.hd hb

end JacquetOccurrence
end

namespace JacquetOccurrence
variable {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,max g r,i,o,w,t,v,k,h} p T.L}
    {D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,h} c.blocks T.L}
    (L : JacquetRun T C.ρ)

/-- Jacquet projection along the ordered word with the prescribed smaller inducing class. -/
def Projected (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (L : JacquetRun T C.ρ)
    (Z : JacquetTarget.{g,max g r,i,o,w,t,v,k,h} p T.L) (m n : ℕ)
    (I : SmoothRep.{0,g,max g r} ℂ c.X.D.inducing.group.X) : Prop :=
  letI := LocalGroup.isNonarchimedean c.X.D.inducing.group
  Nonempty (JacquetProjection.Data (c.X.D.inducing.packet.label c.X.D.inducing.occ)
    (JacquetWord.applyWord L.N C.d m n (Finsupp.single c.inducingClass 1)) Z.code I)

/-- A quotient of the Jacquet module projecting to these factors gives the
initial embedding in the induction with ordered singleton factors. -/
theorem occurs (proj : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v})
    (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    (act' : JacquetHead.Action Z.dual L.U) {m n : ℕ} (hit : Hit C D Z.occ m n)
    {I : SmoothRep.{0,g,max g r} ℂ c.X.D.inducing.group.X} (model : Projected c C L Z m n I) :
    Occurs (c.X.D.inducing.packet.label c.X.D.inducing.occ) I := by
  let := LocalGroup.isNonarchimedean c.X.D.inducing.group
  obtain ⟨data⟩ := model
  refine proj _ _ _ _ data m.factorial (Nat.factorial_pos _) ?_
  rw [ordered]
  exact coefficient L crit act act' hit

end JacquetOccurrence
end Langlands.Endoscopy.CoTempered
