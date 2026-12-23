import Langlands.Endoscopy.CoTempered.MixedStringFamily
import Langlands.Endoscopy.CoTempered.MixedTable
import Langlands.Endoscopy.CoTempered.MixedPairing
import Langlands.Endoscopy.CoTempered.MixedShift
import Langlands.Endoscopy.CoTempered.JacquetRun

/-! # Mixed selection with temperedness on the swap group and in degree above two -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet MixedReplacement MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l h
namespace MixedComponentSelect

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀)
    (dual : W → W) (hρ : dual C.ρ = C.ρ) (hg : dual c.X.block = c.X.block)
    (x y z d : Key K)

/-- The keys are the smaller inducing key, its swap, the tempered base of
the standard modules and the diagonal key. No packet member is selected. -/
structure FamilyInput where
  T : JacquetTable B W
  swap : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L
  run : JacquetRun T C.ρ
  source : JacquetHead.Action swap.dual run.U
  P : MixedPairing.Comparison J y x
  inverse : ∀ v, run.U.symm ⟨(B.P y).group,v⟩ = ⟨(B.P x).group,P.dual v⟩
  F : MixedHead.Family B z y
  Q : MixedHead.Comparison z y d J (MixedShift.replacement c.X C dual hρ hg).blocks F
  E : MixedTable.Fiber T.L z
  keep : (B.P z).I → (B.P y).I
  mixed : (B.P y).I
  old : ∀ j, Q.erase (e (keep j)) = e j
  drop : Q.erase (e mixed) = 0
  L : Module.End ℕ (TableIrr B →₀ ℕ)
  base : MixedTail.FamilyData.{w,max o t,max (r+1) g v,i,o,max g (r+1),g,r,g,r}
    T.spectrum C swap.occ L
  higher : MixedString.FamilyData T.spectrum C swap.occ L base
  fiber : ∀ τ, base.scope.mem τ →
    TableOcc.param T.L τ = natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base →
    ∃ j, τ = E.occ j
  factors : ∀ j (v : B.S.Irr (B.P y).group), (F.standard j).factors v.val ≠ 0 →
    L (atom (TableOcc.code (E.occ j))) ⟨(B.P y).group,v⟩ ≠ 0
  tempered : ∀ τ : TableOcc B, τ.code.1 = (B.P y).group ∨ 2 < (B.index τ.code.1).degree →
    MixedTable.temp τ.code

variable {c C dual hρ hg x y z d}

/-- The two singleton fibers, the character on the swapped side and the
Jacquet coefficients of both inducing members. -/
structure FamilySelected (I : FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d) where
  j : (B.packet z).Occ
  k' : (B.packet y).Occ
  occ : (B.packet x).Occ
  param : TableOcc.param I.T.L (I.E.occ j) =
    natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base
  head : (B.packet y).label k' = I.F.quotient j
  label : (B.packet x).label occ = I.P.dual (I.F.quotient j)
  once : (B.packet y).multiplicity (I.F.quotient j) = 1
  once' : (B.packet x).multiplicity ((B.packet x).label occ) = 1
  pairing : ∀ s, B.sign y k' s = B.sign z j (I.Q.erase s)
  old : ∀ b, B.sign y k' (e (I.keep b)) = JacquetBlocks.shifted (TableOcc.gen I.T.L I.swap.occ)
    C.ρ (C.d+2) C.t (I.T.L.label z b).1 (I.T.L.label z b).2
  mixed : B.sign y k' (e I.mixed) = 1
  positive : MixedTail.word I.T.spectrum C I.swap.occ =
    Finsupp.single ⟨(B.P y).group,I.F.quotient j⟩ (C.m-1).factorial
  negative : JacquetWord.applyWord I.run.N C.d (C.m-1) ((C.t-C.d)/2) (atom c.inducingClass) =
    Finsupp.single ⟨(B.P x).group,(B.packet x).label occ⟩ (C.m-1).factorial

end MixedComponentSelect

/-- Select the inducing member by the standard quotient and the signed
Aubert comparison on the smaller group in case (4c). -/
def MixedComponentSelectFamilyStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀), C.CaseC →
    ∀ {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block} {x y z d : Key K}
      (I : MixedComponentSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d),
    B.TemperedMembers d → B.Paired d → B.Paired y → B.Independent y → J.ECR2 y →
    B.Paired x → B.Independent x → J.ECR2 x → Nonempty (MixedComponentSelect.FamilySelected I)

#check MixedComponentSelectFamilyStatement
end Langlands.Endoscopy.CoTempered
