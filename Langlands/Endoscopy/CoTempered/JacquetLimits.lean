import Langlands.Endoscopy.CoTempered.JacquetMaximal
import Langlands.Endoscopy.CoTempered.JacquetCaseBProof

/-! # Highest orders along the negative Jacquet word -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetOccurrence
open Langlands.Endoscopy.Classification Parameter JacquetBlocks
open scoped Classical
universe u g r i o w t v k a l h
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L} {m n : ℕ}

/-- The vanishing required outside the block support on one tempered row. -/
def Outside (T : JacquetTable B W) (ρ : W) (σ : TableOcc B) : Prop :=
  ∀ e, 2 ≤ e → (ρ,e) ∉ TableOcc.param T.L σ → T.jac ρ e (Finsupp.single σ.code 1) = 0

/-- One more derivative at the end of any prefix gives zero. The next
length after the completed word gives zero on the assigned member. -/
structure Limits (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (L : JacquetRun T C.ρ)
    (Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L) (m n : ℕ) : Prop where
  highest : ∀ j, j ≤ n → L.N (C.d+2*j) (L.string C.d m j (Finsupp.single c.inducingClass 1)) = 0
  stop : L.N (C.d+2*(n+1)) (Finsupp.single Z.code 1) = 0

private theorem zero {ρ : W} (L : JacquetRun T ρ) {σ : TableOcc B} {e : ℕ} (he : 2 ≤ e)
    (hz : T.jac ρ e (Finsupp.single σ.code 1) = 0) :
    L.N e (Finsupp.single (L.U.symm σ.code) 1) = 0 := by
  have ex := (L.commute e he).symm.power_zero_iff 1 σ.code
  rw [pow_one, pow_one] at ex
  exact ex.mp hz

private theorem prefixHit {σ τ : TableOcc B} {d i : ℕ} {ρ : W} (hi : i ≤ n)
    (hit : T.system.ascend ρ d σ n = some τ) :
    ∃ η, T.system.ascend ρ d σ i = some η := by
  induction n generalizing τ with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hi]
    exact ⟨τ,hit⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · exact ⟨τ,hit⟩
    · change (T.system.ascend ρ d σ n).bind (T.system.deriv ρ (d+2*(n+1))) = some τ at hit
      obtain ⟨η,hη,_⟩ := Option.bind_eq_some_iff.mp hit
      exact ih (Nat.le_of_lt_succ h) hη

variable (L : JacquetRun T C.ρ)

private theorem runA (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    {σ : TableOcc B} (le : n ≤ (C.t-C.d)/2)
    (hit : T.system.ascend C.ρ C.d D.occ n = some σ) :
    L.string C.d C.m n (Finsupp.single c.inducingClass 1) =
      Finsupp.single (L.U.symm σ.code) C.m.factorial ∧
    ∀ e, C.d+2*n < e → (TableOcc.param T.L σ).count (C.ρ,e) = c.X.φ₀.count (C.ρ,e) := by
  have mem := C.mem _ le_rfl C.dt rfl
  have hp : 0 < C.m := Multiset.count_pos.mpr mem
  have count : (TableOcc.param T.L D.occ).count (C.ρ,C.d) = C.m := by rw [D.param]; rfl
  have hs : ∀ j, 0 < j → j ≤ n → (TableOcc.param T.L D.occ).count (C.ρ,C.d+2*j) = 1 := by
    intro j hj hle
    rw [D.param]
    have := C.dt
    exact C.single _ (by omega) (by omega) (by omega)
  have res := ascend L crit C.hd count hp hs hit
  rw [inducing L act, D.param] at res
  exact res

private theorem gap (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    {σ : TableOcc B} (le : n ≤ (C.t-C.d)/2)
    (hit : T.system.ascend C.ρ C.d D.occ n = some σ) :
    (C.ρ,C.d+2*n) ∉ TableOcc.param T.L σ := by
  have hd := C.hd
  have ht := C.dt
  have last : ∃ η, (C.ρ,C.d+2*n) ∈ TableOcc.param T.L η ∧
      T.system.deriv C.ρ (C.d+2*n) η = some σ := by
    cases n with
    | zero =>
      refine ⟨D.occ,?_,hit⟩
      rw [D.param, Nat.mul_zero, Nat.add_zero]
      exact C.mem _ le_rfl C.dt rfl
    | succ j =>
      change (T.system.ascend C.ρ C.d D.occ j).bind (T.system.deriv C.ρ (C.d+2*(j+1))) = some σ at hit
      obtain ⟨η,hη,hσ⟩ := Option.bind_eq_some_iff.mp hit
      refine ⟨η,Multiset.count_pos.mp ?_,hσ⟩
      rw [(runA L crit act (by omega) hη).2 _ (by omega), C.single _ (by omega) (by omega) (by omega)]
      exact Nat.one_pos
  obtain ⟨η,mem,hη⟩ := last
  have he : TableOcc.param T.L σ = lowerBlocks C.ρ (C.d+2*n) (TableOcc.param T.L η) :=
    crit.param_deriv _ _ _ _ (by omega) mem hη
  rw [he, mem_lowerBlocks]
  simp only [ne_eq, not_true_eq_false, and_false, false_or, Prod.mk.injEq]
  omega

/-- In the full case each prefix leaves a gap at its final length. The
length immediately after the last one was absent already on the original row. -/
theorem limitsA (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    (act' : JacquetHead.Action Z.dual L.U) (len : n = (C.t-C.d)/2)
    (hit : T.system.ascend C.ρ C.d D.occ n = some Z.occ)
    (off : ∀ j, j ≤ n → ∀ σ, T.system.ascend C.ρ C.d D.occ j = some σ → Outside T C.ρ σ) :
    Limits c C L Z C.m n := by
  have hd := C.hd
  have ht := C.dt
  have hp := C.parity
  constructor
  · intro j hj
    obtain ⟨σ,hσ⟩ := prefixHit hj hit
    have le : j ≤ (C.t-C.d)/2 := hj.trans len.le
    have hz := zero L (σ := σ) (show 2 ≤ C.d+2*j by omega)
      (off j hj σ hσ _ (by omega) (gap L crit act le hσ))
    rw [(runA L crit act le hσ).1, ← Finsupp.smul_single_one, map_smul, hz, smul_zero]
  · rw [← target L act']
    apply zero L (σ := Z.occ) (by omega)
    apply off _ le_rfl _ hit _ (by omega)
    rw [← Multiset.count_eq_zero, (runA L crit act len.le hit).2 _ (by omega)]
    exact Multiset.count_eq_zero_of_notMem (C.absent _ (by omega) (by omega))

private theorem previous_none (crit : T.system.Criterion) (hB : C.CaseB)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) :
    T.system.deriv C.ρ C.d D.occ = none :=
  JacquetDataB.deriv_none (X := c.X) (C := C) crit hB D.occ D.occ
    (fun j hj => by change j ∈ TableOcc.param T.L D.occ; rw [D.param]; exact hj)
    (fun _ _ _ => rfl) (D.values c.lengthParity)

private theorem nextB (crit : T.system.Criterion) (odd : T.system.OddRule T.spectrum.prev)
    (hB : C.CaseB) {σ : TableOcc B} (hit : T.spectrum.prev C.ρ C.d D.occ = some σ)
    (off : Outside T C.ρ σ) : T.jac C.ρ (C.d+2) (Finsupp.single σ.code 1) = 0 := by
  have hd := C.hd
  have hm : (T.system.param D.occ).count (C.ρ,C.d) = C.m := by
    change (TableOcc.param T.L D.occ).count _ = _
    rw [D.param]; rfl
  obtain ⟨τ,hτ,par,gen⟩ := odd _ _ _ C.hd (by rw [hm]; exact Nat.zero_lt_of_lt hB.2.2.1)
    (by rw [hm]; exact hB.2.2.2) (previous_none crit hB D)
  have eq : τ = σ := Option.some_injective _ (hτ.symm.trans hit)
  subst τ
  rw [hm] at par
  change TableOcc.param T.L σ = residualB (TableOcc.param T.L D.occ) C.ρ C.d C.m at par
  rw [D.param] at par
  have supp (j : W × ℕ) : j ∈ TableOcc.param T.L σ ↔ j ∈ c.X.φ₀ := by
    rw [par]
    exact mem_residualB rfl (fun h => hB.1.resolve_left (by omega))
  by_cases hi : C.d+2 ≤ C.t
  · have old := C.mem _ le_rfl C.dt rfl
    have mem := C.mem (C.d+2) (by omega) hi (by omega)
    have count := C.single (C.d+2) (by omega) hi (by omega)
    have cnt : (TableOcc.param T.L σ).count (C.ρ,C.d+2) = 1 := by
      rw [par, residualB, added]
      split <;> simp [Multiset.count_sub, Multiset.count_replicate, count, show C.d-2 ≠ C.d+2 by omega]
    have high : 2 ≤ C.d+2 := by omega
    have srcMem : (C.ρ,C.d+2) ∈ TableOcc.param T.L D.occ := D.param.symm ▸ mem
    obtain ⟨src⟩ := T.top D.occ C.ρ (C.d+2) high srcMem
    obtain ⟨dest⟩ := T.top σ C.ρ (C.d+2) high ((supp _).mpr mem)
    have h₀ : T.system.deriv C.ρ (C.d+2) D.occ = none := by
      apply src.none_iff.mpr
      change (T.jac C.ρ (C.d+2) ^ (TableOcc.param T.L D.occ).count (C.ρ,C.d+2))
        (Finsupp.single D.occ.code 1) = 0
      rw [D.param,count,pow_one]
      exact inside (C := C) crit (by omega) hi (by omega) D
    have h₁ := (crit.deriv_eq_none_iff D.occ C.ρ (C.d+2) high srcMem).mp h₀
    have h₂ : T.system.deriv C.ρ (C.d+2) σ = none := by
      apply (crit.deriv_eq_none_iff _ _ _ high ((supp _).mpr mem)).mpr
      rw [Nat.add_sub_cancel] at h₁ ⊢
      refine .inl ⟨by omega,(supp _).mpr old,?_⟩
      rw [gen _ _ ((supp _).mpr mem), gen _ _ ((supp _).mpr old)]
      exact (h₁.resolve_right (fun h => by omega)).2.2
    have hv := dest.none_iff.mp h₂
    change (T.jac C.ρ (C.d+2) ^ (TableOcc.param T.L σ).count (C.ρ,C.d+2))
      (Finsupp.single σ.code 1) = 0 at hv
    rwa [cnt,pow_one] at hv
  · exact off _ (by omega) (fun h => C.absent _ (by omega) (by omega) ((supp _).mp h))

/-- For odd multiplicity the next power at the bottom is the vanishing full
power. At the higher neighbor use the preserved signs and the remaining bottom copy. -/
theorem limitsB (crit : T.system.Criterion) (odd : T.system.OddRule T.spectrum.prev)
    (act : JacquetHead.Action D.dual L.U) (act' : JacquetHead.Action Z.dual L.U)
    (hB : C.CaseB) (hit : T.spectrum.prev C.ρ C.d D.occ = some Z.occ)
    (off : Outside T C.ρ Z.occ) : Limits c C L Z (C.m-1) 0 := by
  have hd := C.hd
  constructor
  · intro j hj
    have mem := C.mem _ le_rfl C.dt rfl
    obtain ⟨top⟩ := T.top D.occ C.ρ C.d C.hd (D.param.symm ▸ mem)
    have h := top.none_iff.mp (previous_none crit hB D)
    change (T.jac C.ρ C.d ^ (TableOcc.param T.L D.occ).count (C.ρ,C.d))
      (Finsupp.single D.occ.code 1) = 0 at h
    rw [D.param] at h
    have hz := ((L.commute C.d C.hd).symm.power_zero_iff C.m D.occ.code).mp h
    rw [Nat.eq_zero_of_le_zero hj, Nat.mul_zero, Nat.add_zero, JacquetRun.string,
      ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel (le_of_lt hB.2.2.1), ← inducing L act]
    exact hz
  · rw [← target L act']
    exact zero L (σ := Z.occ) (show 2 ≤ C.d+2 by omega) (nextB crit odd hB hit off)

end Langlands.Endoscopy.CoTempered.JacquetOccurrence
