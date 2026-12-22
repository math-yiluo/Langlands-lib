import Langlands.Endoscopy.CoTempered.JacquetRun
import Langlands.Endoscopy.CoTempered.JacquetCaseBProof

/-! # Transport of the two undivided negative Jacquet powers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter JacquetBlocks
open scoped Classical
universe u g r i o w t v k a l h

namespace JacquetRun
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [dec : DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {T : JacquetTable B W} {ρ : W} (L : JacquetRun T ρ)

/-- A successful positive extraction of order `n` gives the negative power of
order `n` at the inverse images, with multiplicity `n!`. -/
private theorem exchange {σ τ : TableOcc B} {d n : ℕ} (hd : 2 ≤ d)
    (h : T.spectrum.single ρ d σ n = some τ) :
    (L.N d ^ n) (Finsupp.single (L.U.symm (TableOcc.code σ)) 1) =
      Finsupp.single (L.U.symm (TableOcc.code τ)) n.factorial :=
  ((L.commute d hd).symm.power_single_iff n _ _ _).mp
    ((T.spectrum.single_eq_some_iff ρ d σ n τ).mp h)

/-- Along a successful positive ascent the parameter is the residual one and
the negative string carries the inverse images with multiplicity `m!`. -/
private theorem ascent (crit : T.system.Criterion) {σ τ : TableOcc B} {d m k : ℕ}
    (hd : 2 ≤ d) (hm : (TableOcc.param T.L σ).count (ρ,d) = m) (hp : 0 < m)
    (hs : ∀ i, 0 < i → i ≤ k → (TableOcc.param T.L σ).count (ρ,d+2*i) = 1)
    (ha : T.system.ascend ρ d σ k = some τ) :
    TableOcc.param T.L τ = residualA (TableOcc.param T.L σ) ρ d (d+2*k) m ∧
    L.string d m k (Finsupp.single (L.U.symm (TableOcc.code σ)) 1) =
      Finsupp.single (L.U.symm (TableOcc.code τ)) m.factorial := by
  induction k generalizing τ with
  | zero =>
    change T.system.deriv ρ d σ = some τ at ha
    have mem : (ρ,d) ∈ TableOcc.param T.L σ := Multiset.count_pos.mp (hm.symm ▸ hp)
    constructor
    · exact (crit.param_deriv _ _ _ _ hd mem ha).trans (first_lowering hm hp)
    · rw [string]
      apply L.exchange hd
      rw [← hm]
      exact ha
  | succ k ih =>
    change (T.system.ascend ρ d σ k).bind (T.system.deriv ρ (d + 2*(k+1))) = some τ at ha
    rw [Nat.mul_succ, ← Nat.add_assoc] at ha
    obtain ⟨υ,hu,ht⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨hφ,he⟩ := ih (fun i hi hi' => hs i hi (by omega)) hu
    have hle : d ≤ d+2*k := by omega
    have hs' : d ≠ d+2*k → (TableOcc.param T.L σ).count (ρ,d+2*k) = 1 :=
      fun _ => hs k (by omega) (by omega)
    have hn : (TableOcc.param T.L σ).count (ρ,d+2*k+2) = 1 := by
      simpa only [Nat.mul_succ, ← Nat.add_assoc] using hs (k+1) (by omega) le_rfl
    have hc : (TableOcc.param T.L υ).count (ρ,d+2*k+2) = 1 := by
      rw [hφ, (next_counts hm hp hd hle hs').2, hn]
    have mem : (ρ,d+2*k+2) ∈ TableOcc.param T.L υ := Multiset.count_pos.mp (by omega)
    have hd' : 2 ≤ d+2*k+2 := by omega
    constructor
    · rw [Nat.mul_succ, ← Nat.add_assoc]
      refine (crit.param_deriv _ _ _ _ hd' mem ht).trans ?_
      change lowerBlocks _ _ (TableOcc.param T.L υ) = _
      rw [hφ]
      exact next_lowering hm hp hd hle hs' hn
    · change T.spectrum.single ρ _ υ ((TableOcc.param T.L υ).count (ρ,d+2*k+2)) = some τ at ht
      rw [hc] at ht
      have h1 := L.exchange hd' ht
      rw [pow_one, Nat.factorial_one] at h1
      rw [string, Module.End.mul_apply, he, Nat.mul_succ, ← Nat.add_assoc,
        ← Finsupp.smul_single_one, map_smul, h1, Finsupp.smul_single_one]

/-- The derivative of order `m-1` transported to the negative side. -/
private theorem previous {σ τ : TableOcc B} {d m : ℕ} (hd : 2 ≤ d)
    (hm : (TableOcc.param T.L σ).count (ρ,d) = m)
    (h : T.spectrum.prev ρ d σ = some τ) :
    (L.N d ^ (m-1)) (Finsupp.single (L.U.symm (TableOcc.code σ)) 1) =
      Finsupp.single (L.U.symm (TableOcc.code τ)) (m-1).factorial := by
  rw [← hm]
  exact L.exchange hd h

/-- A nonzero coefficient of a singleton at the inverse image of `υ` forces
the occurrence to be `υ`. -/
private theorem detect {τ υ : TableOcc B} {x : TableIrr B} {n : ℕ}
    (he : L.U.symm (TableOcc.code υ) = x)
    (hn : (Finsupp.single (L.U.symm (TableOcc.code τ)) n) x ≠ 0) : τ = υ := by
  apply T.code
  apply L.U.symm.injective
  rw [he]
  by_contra h
  exact hn (Finsupp.single_eq_of_ne (Ne.symm h))

variable {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}

/-- The inverse image of the assigned inducing occurrence is the inducing class. -/
private theorem inducing (act : JacquetHead.Action D.dual L.U) :
    L.U.symm (TableOcc.code D.occ) = c.inducingClass := by
  have he : L.U.symm (TableOcc.code D.occ) =
      ⟨(B.P c.pres.residual).group,(B.packet c.pres.residual).label c.T.inducingOcc⟩ :=
    JacquetHead.preimage act D.assigned c.T.inducingOcc
  rw [he, c.mark.inducing]
  rfl

/-- The inverse image of the assigned marked ambient occurrence is the ambient class. -/
private theorem ambient (act : JacquetHead.Action D.dual L.U) (A : JacquetAmbient c T D) :
    L.U.symm (TableOcc.code (A.dual c.y.2)) = c.ambientClass := by
  have he : L.U.symm (TableOcc.code (A.dual c.y.2)) =
      ⟨(B.P c.key).group,(B.packet c.key).label (c.N.matchOcc ⟨c.y.1,c.y.2⟩)⟩ :=
    JacquetHead.preimage act A.assigned _
  rw [he,c.N.preserves]
  rfl

/-- Off the GL line, the ambient parameter has the counts of the inducing one. -/
private theorem sameCounts {A : JacquetAmbient c T D} (H : A.Laws) (hne : c.X.block ≠ ρ)
    (e : ℕ) : (TableOcc.param T.L (A.dual c.y.2)).count (ρ,e) = c.X.φ₀.count (ρ,e) := by
  rw [H.param, Multiset.count_add, Multiset.count_replicate]
  split_ifs with h
  · exact absurd (congrArg Prod.fst h) hne
  · rfl

/-- The string of case (a) for any occurrence with the counts of `φ₀` on the
removal line. -/
private theorem chain {C : StarChain c.X.φ₀ c.X.p₀} (L : JacquetRun T C.ρ)
    (crit : T.system.Criterion) {σ τ : TableOcc B}
    (counts : ∀ e, (TableOcc.param T.L σ).count (C.ρ,e) = c.X.φ₀.count (C.ρ,e))
    (ha : T.system.ascend C.ρ C.d σ ((C.t-C.d)/2) = some τ) :
    L.string C.d C.m ((C.t-C.d)/2) (Finsupp.single (L.U.symm (TableOcc.code σ)) 1) =
      Finsupp.single (L.U.symm (TableOcc.code τ)) C.m.factorial := by
  have hp : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  refine (L.ascent crit C.hd (counts C.d) hp ?_ ha).2
  intro j hj hj'
  rw [counts]
  have := C.dt
  exact C.single _ (by omega) (by omega) (by omega)

/-- In case (b) the derivative of order `m-1` at the marked ambient
occurrence exists. -/
private theorem prev_exists {C : StarChain c.X.φ₀ c.X.p₀} (crit : T.system.Criterion)
    (odd : T.system.OddRule T.spectrum.prev) (hB : C.CaseB)
    {A : JacquetAmbient c T D} (H : A.Laws) (hne : c.X.block ≠ C.ρ) :
    ∃ τ, T.spectrum.prev C.ρ C.d (A.dual c.y.2) = some τ := by
  have sub : ∀ j ∈ c.X.φ₀, j ∈ TableOcc.param T.L (A.dual c.y.2) := by
    rw [H.param]
    exact fun j hj => Multiset.mem_add.mpr (Or.inl hj)
  have hn := JacquetDataB.deriv_none (X := c.X) (C := C) crit hB (A.dual c.y.2) D.occ
    sub (H.restrict c.y.2) (D.values c.lengthParity)
  have hc : (T.system.param (A.dual c.y.2)).count (C.ρ,C.d) = C.m := sameCounts H hne C.d
  obtain ⟨τ,ht,-⟩ := odd (A.dual c.y.2) C.ρ C.d C.hd
    (by rw [hc]; exact Nat.zero_lt_of_lt hB.2.2.1) (by rw [hc]; exact hB.2.2.2) hn
  exact ⟨τ,ht⟩

end JacquetRun

open JacquetRun in
/-- Negative Jacquet strings on the inducing and marked ambient classes in
both cases of AGIKMS §§7.4–7.5. -/
theorem jacquetRun : JacquetRunStatement.{u,g,r,i,o,w,t,v,k,a,l,h} := by
  intro criterion odd V _ _ K B J Λ S R W _ ok c b C T D E L act act'
  have crit : T.system.Criterion := criterion T.spectrum
    (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top
  have counts : ∀ e, (TableOcc.param T.L D.occ).count (C.ρ,e) = c.X.φ₀.count (C.ρ,e) := by
    rw [D.param]
    exact fun _ => rfl
  constructor
  · intro _
    constructor
    · intro ha
      have he := chain (C := C) (c := c) L crit counts ha
      rwa [L.inducing (D := D) act, L.inducing (D := E) act'] at he
    · intro A A' H hne hn τ ha
      have he := chain (C := C) (c := c) L crit (sameCounts H hne) ha
      rw [L.ambient act A] at he
      rw [he] at hn
      exact L.detect (L.ambient act' A') hn
  · intro hB prev
    constructor
    · intro hp
      have he := L.previous C.hd (counts C.d) hp
      rwa [L.inducing (D := D) act, L.inducing (D := E) act'] at he
    · intro A A' H hne hn
      obtain ⟨τ,hp⟩ := prev_exists crit (odd T.spectrum T.top prev) hB H hne
      have he := L.previous (m := C.m) C.hd (sameCounts H hne C.d) hp
      rw [L.ambient act A] at he
      rw [he] at hn
      exact hp.trans (congrArg some (L.detect (L.ambient act' A') hn))

end Langlands.Endoscopy.CoTempered
