import Langlands.Endoscopy.CoTempered.StarPacketB

/-! # The penultimate derivative in the induction on packets -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter JacquetBlocks
open scoped Classical
universe u g r i o w t v k a l h j

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {T : JacquetTable B W} {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}

namespace StarLiftB

private theorem penultimate (hc : C.CaseB) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (crit : T.system.Criterion) (odd : T.system.OddRule T.spectrum.prev) :
    ∃ τ, T.spectrum.prev C.ρ C.d D.occ = some τ ∧
      TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m := by
  have hp : T.system.param D.occ = c.X.φ₀ := D.param
  have hd := C.mem _ le_rfl C.dt rfl
  have hm : (C.ρ,C.d) ∈ T.system.param D.occ := hp.symm ▸ hd
  have hn : T.system.deriv C.ρ C.d D.occ = none := by
    rw [crit.deriv_eq_none_iff _ _ _ C.hd hm, hp]
    have he := hc.2.1
    rw [D.values c.lengthParity _ _ hd] at he
    by_cases h₂ : C.d = 2
    · right
      refine ⟨h₂, ?_⟩
      rw [h₂] at he
      change TableOcc.gen T.L D.occ C.ρ 2 = -1
      simpa [correction, formalValue] using he
    · have := C.hd
      have hl := hc.1.resolve_left h₂
      refine .inl ⟨by omega, hl, fun hg => ?_⟩
      have hev : Even (C.d - 2) ↔ Even C.d := by simp only [Nat.even_iff]; omega
      change TableOcc.gen T.L D.occ C.ρ C.d = TableOcc.gen T.L D.occ C.ρ (C.d - 2) at hg
      rw [formalValue, ite_eq_right (by omega), D.values c.lengthParity _ _ hl, ← hg] at he
      have hz : correction c.X.φ₀ C.ρ (C.d - 2) = correction c.X.φ₀ C.ρ C.d := by
        simp only [correction, hev]
      rw [hz] at he
      have heq : correction c.X.φ₀ C.ρ C.d * TableOcc.gen T.L D.occ C.ρ C.d = 0 := by
        linear_combination he / 2
      have hu : correction c.X.φ₀ C.ρ C.d ≠ 0 := by unfold correction; split <;> simp
      have hs := TableOcc.gen_sq T.L D.occ C.ρ C.d
      rw [(mul_eq_zero.mp heq).resolve_left hu] at hs
      norm_num at hs
  obtain ⟨τ, hτ, hφ, _⟩ := odd D.occ C.ρ C.d C.hd (Multiset.count_pos.mpr hm)
    (by rw [hp]; exact hc.2.2.2) hn
  rw [hp] at hφ
  exact ⟨τ,hτ,hφ⟩

private theorem none_iff {α β : Type i} (h : α = β) {s : Option α} {t : Option β}
    (he : HEq s t) : s = none ↔ t = none := by
  subst β
  rw [eq_of_heq he]

omit [DecidableEq W] in
private theorem other (b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) :
    b.X.D.su = none ↔ ¬ B.C.goodType (B.P b.key).group (b.pres.gl b.T.j) := by
  rw [none_iff (congrArg StarMember.J b.T.ambient) b.T.su, starGenerator]
  split
  · rename_i hg
    exact iff_of_false (Option.some_ne_none _) (not_not.mpr hg)
  · rename_i hn
    exact iff_of_true rfl hn

private theorem sameValue {x y : StarMember.{g,r,i,o}} {s : Option x.J} {t : Option y.J}
    (h : x = y) (he : HEq s t) : x.value s = y.value t := by
  subst y
  rw [eq_of_heq he]

private def atBase (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (A : JacquetMark.{u,g,r,i,o,w,max o t,j} T.system c.X D.occ) : Setting.{w,max o t,j} T.system :=
  { A.T with
    p₀ := c.X.p₀
    pairing₀ := by
      rw [A.blocks, A.atBase]
      exact D.values c.lengthParity }

variable {τ : TableOcc B} (L : StarLiftB.{u,g,r,i,o,w,t,v,k,a,l,h,j} c C T D τ)

private def resized : StarCaseData.{u,g,r,i,o,w} W :=
  { L.b.X with
    dim := c.X.dim
    degree := by
      refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl ?_)) L.b.X.degree
      exact fun z hz => congrArg (· * z.2) (L.dim z hz).symm }

private theorem signs (hu : c.X.D.su ≠ none) :
    Nonempty (JacquetSignB.{u,g,r,i,o,w,max o t,j} T.system T.spectrum.prev c.X L.resized C) := by
  obtain ⟨A,A',ha⟩ := L.marks (of_not_not (fun hn => hu ((other c).mpr hn)))
  have hb : L.b.X.D.b = c.X.D.b := by unfold StarData.b; rw [L.change.factors]
  exact ⟨{
    TX := atBase D A
    TY := atBase L.E A'
    inputsX := ⟨A.inputs.upper, A.inputs.lower, A.inputs.branch⟩
    inputsY := ⟨A'.inputs.upper, A'.inputs.lower, A'.inputs.branch⟩
    φ₀X := A.blocks
    φ₀Y := A'.blocks
    p₀X := rfl
    p₀Y := rfl
    bX := A.label
    bY := A'.label.trans L.label
    nX := A.length
    nY := A'.length.trans hb
    πX := A.summand
    πY := A'.summand
    hntX := A.hnt
    hntY := A'.hnt
    valueX := A.marked
    valueY := A'.marked
    ambient := ha }⟩

private def data (hτ : T.spectrum.prev C.ρ C.d D.occ = some τ) :
    JacquetSpectrumB.{u,g,r,i,o,w,max o t,max (r+1) g v,j} T.spectrum c.X L.resized C where
  n' := L.change.n'
  ψ₀' := L.change.ψ₀'
  φπ₀' := L.change.φπ₀'
  factors := L.change.factors
  kK := L.change.kK
  kP := L.change.kP
  kM := L.change.kM
  kQ := L.change.kQ
  K := L.change.K
  Pup := L.change.Pup
  Plow := L.change.Plow
  Q := L.change.Q
  split := L.change.split
  split' := L.change.split'
  splitP := L.change.splitP
  splitL := L.change.splitL
  dim_eq := rfl
  block := L.label
  σ₀ := D.occ
  σ₀' := L.E.occ
  param₀ := D.param
  param₀' := L.E.param
  value₀ := D.values c.lengthParity
  value₀' := L.E.values L.b.lengthParity
  residual := hτ.trans (congrArg some L.target.symm)
  type := (other c).trans ((not_congr L.same).trans (other L.b).symm)
  sign hu := Classical.choice (L.signs hu)
  residualValue := sameValue L.residual L.generator

end StarLiftB

theorem starPacketB : StarPacketBStatement.{u,g,r,i,o,w,t,v,k,a,l,h,j} := by
  intro crit odd step sum V _ _ K B J Λ S R W _ ok c C hc T D prev lift
  have hs := crit T.spectrum (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top
  obtain ⟨τ,hτ,hφ⟩ := StarLiftB.penultimate hc D hs (odd T.spectrum T.top prev)
  obtain ⟨L⟩ := lift τ hτ hφ
  have hb := step sum c.X L.resized C hc ((L.data hτ).toData c.blocks crit odd
    (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top prev)
  exact ⟨L.b.X.D,hb.1,hb.2,.inl ⟨L.b,rfl⟩⟩

end Langlands.Endoscopy.CoTempered
