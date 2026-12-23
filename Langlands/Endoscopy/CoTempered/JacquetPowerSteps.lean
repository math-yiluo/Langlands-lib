import Langlands.Endoscopy.CoTempered.StarPowerRow
import Langlands.Endoscopy.CoTempered.JacquetPlane

/-! # Jacquet induction using powers on the source packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne PacketCoordinates
open JacquetBlocks JacquetOccurrence JacquetGamma
open scoped Classical
universe u g r i o w t v k a l s f q j z s₁ s₂

namespace StarPowerRow
variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c}
    {τ : TableOcc (L.table G.extension)} {D : JacquetRetained.Smaller c.T τ}

local notation "B₀" => L.table G.extension

private theorem tempered (M : StarPowerRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z)
    (σ : TableOcc B₀) (e : StarCoordinates c.X.D.factors σ.key.G c.T.base) :
    Nonempty (TemperedBlockLabels M.T.L c.blocks.basis σ.key e) :=
  (congrArg (fun J => Nonempty (TemperedBlockLabels J c.blocks.basis σ.key e))
    M.labels).mpr (Z.tempered _ σ.tempered _)

set_option maxHeartbeats 1800000 in
/-- Representation data for one string on a row with packet powers. The two order
parameters count the bottom derivatives and the subsequent single steps. -/
structure Word (M : StarPowerRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z)
    (C : StarChain c.X.φ₀ c.X.p₀) (H : JacquetField.{u,g,r,i,o,w,t,v,k,a,l,s} U M.T Z D)
    (m n : ℕ) where
  δ : Λ
  line : Z.Z.f δ = C.ρ
  run : JacquetRun M.T C.ρ
  perm : run.U = M.perm
  packing : Packing.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,s₁,s₂} c C run H.Y
    (((B₀).packet H.Q.key).label H.Q.occ) H.Q.m₀ δ m n
  rows : ∀ (P : JacquetSelection c C M.T H.Y H.R H.N H.Q δ m n)
      (good : StarGoodBlocksStatement.{u,g,max g r,i,o,max u 1,t,v,k}),
    (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) →
    Nonempty (JacquetRow c M.T M.D) ∧ Nonempty (JacquetRow (P.choice good).b M.T (P.choice good).E) ∧
    Nonempty (JacquetLineData.{u,g,max g r,i,o,w,t,v,k,a,l,s,f,q} c M.T M.D) ∧
    Nonempty (JacquetLineData.{u,g,max g r,i,o,w,t,v,k,a,l,s,f,q}
      (P.choice good).b M.T (P.choice good).E) ∧
    (¬Even c.X.D.b → (∀ e, (c.X.block,e) ∉ c.X.φ₀) →
      JacquetProduct.Realized.{u,g,max g r,i,o,w,t,v,k,a,l,f,q,j,z}
        c (P.choice good).b C run H.Q.m₀ δ m n)

set_option maxHeartbeats 2400000 in
/-- Supply the induction data at a successful string. Vanishing is
required just at the source and the occurrences along this string. -/
theorem Word.induction {M : StarPowerRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z}
    {C : StarChain c.X.φ₀ c.X.p₀} {H : JacquetField.{u,g,r,i,o,w,t,v,k,a,l,s} U M.T Z D}
    {m n : ℕ} (P : Word.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} M C H m n)
    (rules : JacquetInduction.Rules.{u,g,r,i,o,w,t,v,k,a,l,s,f,q}) (range : StandardRange B₀)
    (good : ((B₀).P c.mark.ordinary.key).bad = 0)
    (outside : Outside M.T C.ρ M.D.occ)
    (step : (C.CaseA ∧ m = C.m ∧ n = (C.t-C.d)/2 ∧
        M.T.system.ascend C.ρ C.d M.D.occ n = some τ ∧
        TableOcc.param M.T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m ∧
        ∀ j, j ≤ n → ∀ σ, M.T.system.ascend C.ρ C.d M.D.occ j = some σ →
          Outside M.T C.ρ σ) ∨
      (C.CaseB ∧ m = C.m-1 ∧ n = 0 ∧ M.T.spectrum.prev C.ρ C.d M.D.occ = some τ ∧
        TableOcc.param M.T.L τ = residualB c.X.φ₀ C.ρ C.d C.m ∧ Outside M.T C.ρ τ)) :
    Nonempty (JacquetInduction.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} c C M.T M.D τ m n) := by
  have act : JacquetHead.Action M.D.dual P.run.U := by rw [P.perm]; exact M.action
  have dual := H.dual.trans M.dual.symm
  have act' : JacquetHead.Action H.Y.dual P.run.U := by rw [dual]; exact act
  have source := Z.ordinary P.δ
  rw [P.line] at source
  refine ⟨⟨D.y,D.q,H.Y,H.occ,H.R,Z.catalog,H.N,H.Q,P.δ,range,H.realization,H.inputs,H.line,
    P.run,act,dual,outside,P.packing,H.blocks,H.swapped,P.rows,L.presents _ _,L.presents _ _,
    source,H.same,?_⟩⟩
  obtain ⟨e⟩ := Z.coordinates H.Y.occ.key
  have labels := M.tempered H.Y.occ e
  have crit := rules.criterion M.T.spectrum (fun σ b n _ _ => TableOcc.gen_sq M.T.L σ b n) M.T.top
  rcases step with ⟨ha,rfl,rfl,hit,param,off⟩ | ⟨hb,rfl,rfl,hit,param,off⟩
  · let recov := Packing.recoveryA.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,s₁,s₂}
      (D := M.D) (c := c) (C := C) (T := M.T) (Z := H.Y) (L := P.run) P.packing rules.proj crit
      act act' ha (by rw [H.occ]; exact hit) outside off
    exact JacquetTail.compareA (Z := H.Y) H.Q C labels.some source good M.nobad
      (by rw [H.occ]; exact param) recov
  · let recov := Packing.recoveryB.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,s₁,s₂}
      (D := M.D) (c := c) (C := C) (T := M.T) (Z := H.Y) (L := P.run) P.packing rules.proj crit
      (rules.odd M.T.spectrum M.T.top M.previous) act act' hb (by rw [H.occ]; exact hit)
      outside (by rw [H.occ]; exact off)
    exact JacquetTail.compareB (Z := H.Y) H.Q C labels.some source good M.nobad hb
      (by rw [H.occ]; exact param) recov

set_option maxHeartbeats 3000000 in
/-- Recover the two smaller rows on the packet table. The row at the
split plane is needed only if no retained presentation exists. -/
theorem recursion (M : StarPowerRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z)
    (P : c.X.Parabolics)
    (rules : JacquetInduction.Rules.{u,g,r,i,o,w,t,v,k,a,l,s,f,q}) (range : StandardRange B₀)
    (good : ((B₀).P c.mark.ordinary.key).bad = 0)
    (inf : Infinitesimal c.X.D.factors)
    (supp : ∀ j, (Z.M.label c.mark.ordinary.key j).1 ∈ Set.range c.blocks.label)
    (lines : ∀ h ∈ c.mark.hnt.m₀, Z.Z.f h.ρ ∈ Set.range c.blocks.label)
    (outside : ∀ ρ σ, Outside M.T ρ σ)
    (family : ¬ c.X.Almost P → ∀ (C : StarChain c.X.φ₀ c.X.p₀) τ,
      (C.CaseA ∧ M.T.system.ascend C.ρ C.d M.D.occ ((C.t-C.d)/2) = some τ ∨
        C.CaseB ∧ M.T.spectrum.prev C.ρ C.d M.D.occ = some τ) →
      c.pres.residual.G.SameFamily τ.key.G ∧ (G.extension = none →
        (B₀).C.det ((B₀).P τ.transpose).blocks = (B₀).C.det ((B₀).P c.pres.residual).blocks))
    (even : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA →
      ∀ τ, M.T.system.ascend C.ρ C.d M.D.occ ((C.t-C.d)/2) = some τ →
      TableOcc.param M.T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
      ∀ D : JacquetRetained.Smaller c.T τ, ∃ H : JacquetField.{u,g,r,i,o,w,t,v,k,a,l,s} U M.T Z D,
      Nonempty (Word.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,max g r,s₁} M C H C.m ((C.t-C.d)/2)))
    (odd : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseB →
      ∀ τ, M.T.spectrum.prev C.ρ C.d M.D.occ = some τ →
      TableOcc.param M.T.L τ = residualB c.X.φ₀ C.ρ C.d C.m →
      ∀ D : JacquetRetained.Smaller c.T τ, ∃ H : JacquetField.{u,g,r,i,o,w,t,v,k,a,l,s} U M.T Z D,
      Nonempty (Word.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} M C H (C.m-1) 0))
    (boundary : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA →
      ∀ τ, M.T.system.ascend C.ρ C.d M.D.occ ((C.t-C.d)/2) = some τ →
      TableOcc.param M.T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
      c.X.D.b = 1 → residualA c.X.φ₀ C.ρ C.d C.t C.m = 0 →
      ¬ Nonempty (JacquetRetained.Smaller c.T τ) →
      Nonempty (JacquetEndpoint.Boundary.{u,g,max g r,i,o,w,t,v,k,a,l,s,f,q,j,z} c C M.T M.D)) :
    JacquetRecursion.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} L (G := G) c P M.T M.D := by
  constructor
  · intro h C ha τ hit param
    by_cases small : Nonempty (JacquetRetained.Smaller c.T τ)
    · obtain ⟨H,⟨word⟩⟩ := even h C ha τ hit param small.some
      have off : ∀ j, j ≤ (C.t-C.d)/2 → ∀ σ, M.T.system.ascend C.ρ C.d M.D.occ j = some σ →
          Outside M.T C.ρ σ := fun _ _ σ _ => outside C.ρ σ
      refine .inl ⟨word.induction rules range good (outside C.ρ _)
        (.inl ⟨ha,rfl,rfl,hit,param,off⟩),⟨?_⟩,off⟩
      exact JacquetInduction.Original.ofLabels.{u,g,r,i,o,w,t,v,k,a,l} (c := c)
        c.blocks.weilFamily inf Z.Z (Z.tempered _ c.mark.ordinary.temp c.mark.ordinary.coord).some
        (L.presents _ _) good supp lines
    · obtain ⟨same,det⟩ := family h C τ (.inl ⟨ha,hit⟩)
      obtain ⟨e⟩ := Z.coordinates τ.key
      have alt := JacquetRetained.restoreA (τ := τ) c.blocks (M.tempered τ e).some C range det same param
      obtain ⟨one,empty⟩ := alt.resolve_right small
      exact .inr (boundary h C ha τ hit param one empty small)
  · intro h C hb τ hit param
    obtain ⟨same,det⟩ := family h C τ (.inr ⟨hb,hit⟩)
    obtain ⟨e⟩ := Z.coordinates τ.key
    obtain ⟨D⟩ := JacquetRetained.restoreB (τ := τ) c.blocks (M.tempered τ e).some C range det same hb param
    obtain ⟨H,⟨word⟩⟩ := odd h C hb τ hit param D
    exact ⟨word.induction rules range good (outside C.ρ _)
      (.inr ⟨hb,rfl,rfl,hit,param,outside C.ρ τ⟩),outside C.ρ τ⟩

open JacquetSegments
open JacquetEndpoint (Boundary Comparison wholeTarget chain)

set_option maxHeartbeats 1600000 in
/-- Data on the negative string at a degree-zero target. The standard
module of the assigned member may be presented with any remainder. -/
structure Packed (M : StarPowerRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z)
    (C : StarChain c.X.φ₀ c.X.p₀)
    (Y : JacquetTarget.{g,max g r,i,o,w,t,v,k,s} (PacketTable.Presentation.whole B₀ τ.transpose) M.T.L) where
  δ : Λ
  line : Z.Z.f δ = C.ρ
  run : JacquetRun M.T C.ρ
  perm : run.U = M.perm
  H : LocalGroup.{g}
  π : H.Irr.{g,max g r}
  rest : HalfMultisegment Λ
  standard : S.IsStandardModule (((B₀).packet τ.transpose).label Y.inducing) rest π
  packing : Packing.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,s₁,s₂} c C run Y π rest δ C.m 0
  same : (B₀).C.goodType ((B₀).P c.key).group (c.pres.gl c.T.j) →
    Nonempty (Comparison.{u,g,max g r,i,o,w,t,v,k,a,l,s,f,q,j,z} c C M.T M.D δ)

set_option maxHeartbeats 2200000 in
/-- Recover the required segment inclusion at the empty endpoint from
packing on the identity presentation. -/
theorem boundary (M : StarPowerRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z)
    (C : StarChain c.X.φ₀ c.X.p₀) (ha : C.CaseA)
    (hit : M.T.system.ascend C.ρ C.d M.D.occ ((C.t-C.d)/2) = some τ)
    (param : TableOcc.param M.T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m)
    (one : c.X.D.b = 1) (empty : residualA c.X.φ₀ C.ρ C.d C.t C.m = 0)
    (assigned : U.Assigned) (rules : JacquetInduction.Rules.{u,g,r,i,o,w,t,v,k,a,l,s,f,q})
    (inf : JacquetGamma.Infinitesimal c.X.D.factors) (outside : ∀ σ, Outside M.T C.ρ σ)
    (realize : ∀ Y : JacquetTarget.{g,max g r,i,o,w,t,v,k,s}
      (PacketTable.Presentation.whole B₀ τ.transpose) M.T.L, Y.occ = τ → Y.dual = U.J →
      Nonempty (Packed.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} (τ := τ) M C Y)) :
    Nonempty (Boundary.{u,g,max g r,i,o,w,t,v,k,a,l,s,f,q,j,z} c C M.T M.D) := by
  have basis : W ↪ U.R.Class := by rw [← M.infinitesimal]; exact M.D.basis
  obtain ⟨Y,occ,dual⟩ := wholeTarget U assigned basis (param.trans empty)
  obtain ⟨P⟩ := realize Y occ dual
  have act : JacquetHead.Action M.D.dual P.run.U := by rw [P.perm]; exact M.action
  have act' : JacquetHead.Action Y.dual P.run.U := by rw [dual,← M.dual]; exact act
  have source := Z.ordinary P.δ
  rw [P.line] at source
  refine ⟨⟨one,empty,P.δ,JacquetBasisA.ofFamily c.blocks.weilFamily (L.presents _ _) inf source,
    ?_,P.same⟩⟩
  obtain ⟨hd,ht,_⟩ := chain C empty
  have len : (C.t-C.d)/2 = 0 := by rw [hd,ht]
  have crit := rules.criterion M.T.spectrum (fun σ b n _ _ => TableOcc.gen_sq M.T.L σ b n) M.T.top
  let pack : Packing.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,s₁,s₂} c C P.run Y P.π P.rest P.δ C.m
      ((C.t-C.d)/2) := by rw [len]; exact P.packing
  let recov := Packing.recoveryA.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,s₁,s₂}
    (D := M.D) (c := c) (C := C) (T := M.T) (Z := Y) (L := P.run) pack rules.proj crit
    act act' ha (by rw [occ]; exact hit) (outside _) (fun _ _ σ _ => outside σ)
  have pos : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have parts := (recov.recover C.hd pos c.mark.hnt.standard₀ P.standard).2.1
  rw [parts]
  exact Multiset.le_add_left _ _

end StarPowerRow
end Langlands.Endoscopy.CoTempered
