import Langlands.Endoscopy.CoTempered.JacquetPacketA

/-! # The ascending Jacquet step on marked packet occurrences -/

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

private theorem cotValues (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) (b : W) (n : ℕ) (hm : (b,n) ∈ c.X.φ₀) :
    c.X.p₀ b n = T.system.cotValue D.occ b n := by
  change _ = correction (TableOcc.param T.L D.occ) b n * TableOcc.gen T.L D.occ b n
  rw [D.param]
  exact D.values c.lengthParity b n hm

private theorem packetAscent (ha : JacquetAscentStatement.{w,max o t})
    (hc : C.CaseA) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) (crit : T.system.Criterion) :
    ∃ τ, T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ ∧
      TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m := by
  have hp : T.system.param D.occ = c.X.φ₀ := D.param
  have hd := C.mem _ le_rfl C.dt rfl
  have hm : (C.ρ,C.d) ∈ T.system.param D.occ := hp.symm ▸ hd
  have hn : T.system.deriv C.ρ C.d D.occ ≠ none := by
    apply DerivativeSystem.first_nonzero crit C.hd hm
    intro h
    rw [hp] at h
    have he := (hc.resolve_left (not_not.mpr h)).2
    rw [← cotValues T D _ _ hd, he]
    unfold formalValue
    split
    · rfl
    · exact cotValues T D _ _ (h.resolve_left (by omega))
  have dt := C.dt
  have parity := C.parity
  have he : C.d + 2*((C.t-C.d)/2) = C.t := by omega
  obtain ⟨τ, ht, hτ, _⟩ := ha T.system crit D.occ C.ρ C.d ((C.t-C.d)/2) C.hd hm hn
    (fun i hi hle => by rw [hp]; exact C.single _ (by omega) (by omega) (by omega))
    (fun h e hm' => by
      rw [hp] at hm'
      refine ⟨c.blocks.length_pos hm', ?_⟩
      have := c.lengthParity _ _ _ hm' hd
      rw [Nat.even_iff]; omega)
  rw [he, hp] at hτ
  exact ⟨τ,ht,hτ⟩

private theorem none_of_heq {α β : Type i} (he : α = β) {x : Option α}
    (hx : HEq x (none : Option β)) : x = none := by
  subst β
  exact eq_of_heq hx

private theorem otherMark (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (hn : ¬ B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) :
    c.X.D.su = none ∧ (c.X.block = C.ρ → c.X.D.b % 2 ≠ C.d % 2) := by
  constructor
  · have hu := c.T.su
    rw [starGenerator, dite_eq_right hn] at hu
    exact none_of_heq (congrArg StarMember.J c.T.ambient) hu
  · intro hb he
    apply hn
    apply (c.blocks.parity C.d (by rw [hb]; exact C.mem _ le_rfl C.dt rfl)).mpr
    rw [Nat.even_iff, Nat.even_iff, he]

private theorem targetData {τ : TableOcc B} (A : JacquetLiftA.{u,g,r,i,o,w,t,v,k,a,l,h,j} c C T D τ) :
    T.system.param τ = A.Y.φ₀ ∧
    (∀ b n, (b,n) ∈ A.Y.φ₀ → A.Y.p₀ b n = T.system.cotValue τ b n) ∧
    ((∃ b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok, A.Y.D = b.X.D) ∨
      (A.Y.D.b = 1 ∧ A.Y.D.factors.n = 0 ∧ A.Y.D.ambient = A.Y.D.residual ∧ HEq A.Y.D.su A.Y.D.eτ)) := by
  rcases A.target with ⟨b,E,hy,he⟩ | ⟨hy,he,hb,ha,hs⟩
  · rw [hy, ← he]
    exact ⟨E.param,cotValues T E,.inl ⟨b,rfl⟩⟩
  · refine ⟨he.trans hy.symm, ?_, .inr ⟨hb,?_,ha,hs⟩⟩
    · simp [hy]
    · rw [← A.Y.degree, hy]; simp

theorem jacquetPacketA : JacquetPacketAStatement.{u,g,r,i,o,w,t,v,k,a,l,h,j} := by
  intro criterion ascent step initial raw zeta expansion tensor spectrum block segment
    V inst top K B J Λ S R W dec ok c C hc T D lift
  have crit : T.system.Criterion := criterion (tableSpectrum B T.L T.code T.jac)
    (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top
  obtain ⟨τ,ht,hp⟩ := packetAscent ascent hc T D crit
  obtain ⟨A⟩ := lift τ ht hp
  obtain ⟨hy,hv,hfamily⟩ := targetData A
  have changeParam : A.Y.φ₀ = residualA c.X.φ₀ C.ρ C.d C.t C.m := hy.symm.trans hp
  obtain ⟨F⟩ := expansion tensor spectrum block segment c.X A.Y C A.length changeParam A.models
  have hd := C.mem _ le_rfl C.dt rfl
  let data : JacquetDataA.{u,g,r,i,o,w,max o t,j} c.X A.Y C := {
    dim := A.dim
    pos := c.blocks.dim_pos hd
    lengths := fun _ h => c.blocks.length_pos h
    label := A.label
    length := A.length
    parity := fun _ h => c.lengthParity _ _ _ h hd
    residual := A.residual
    generator := A.generator
    S := T.system
    criterion := crit
    σ := D.occ
    σ' := τ
    param := D.param
    param' := hy
    values := cotValues T D
    values' := hv
    identifies := fun _ h => Option.some.inj (h.symm.trans ht)
    marks := by
      rcases A.marks with ⟨hn,hs⟩ | h
      · have ho := otherMark c C hn
        exact .inl ⟨ho.1,hs,ho.2⟩
      · exact .inr h
    factors := F }
  obtain ⟨_,_,_,hlt,_,_,he⟩ := step ascent initial raw zeta c.X A.Y C hc data
  exact ⟨A.Y.D,hlt,he,hfamily⟩

end Langlands.Endoscopy.CoTempered
