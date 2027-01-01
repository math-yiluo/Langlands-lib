import Langlands.Stabilization.Geometric.Descent.ExtendedTransfer
import Langlands.Stabilization.Geometric.Descent.DerivedOrbit

/-! # Descent of a transfer column on the support of a stable coefficient -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Stabilization.Geometric.Descent.Transfer

variable {F : Type} [Field F] [NumberField F] {G Q G' Q' : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {a : A.Γ}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}

/-- Ordinary Jordan data with no condition of global rationality on the
 semisimple point. -/
structure Column (a : A.Γ) where
  H : GlobalKGroup F
  j : G.Indices S
  k : H.Indices S
  x : Q.ComponentPoints S (q.indicesAt S j)
  d : LocalDescendant q x k
  Z : GlobalCentralTorus H
  ζ : Z.Character
  U : GeometricTests ζ S
  D : DistributionBasis ζ S U
  J : JordanSlice d χ ζ
  R : J.GermTransport A D .ordinary
  components : Subsingleton (LocalRationalComponents x)
  basis : R.BasisOn (J.ordinaryFamily A a.1)
  index : ↥(D.ΓunipAt k)
  jordan : adjoin R components basis index = a

/-- Ordinary data supplied by a bounded rational lift in the simply
 connected derived case. -/
def Column.ofInner {K : ∀ i, Levels (G.component i).G} {c : RationalFibre q (A.semisimple a)}
    {p : RationalFibre.BoundedRep K c} (Y : InnerSlice W p)
    (h : Q.toMultipleGroup.SimplyConnectedDerived) : Column a where
  H := Y.H
  j := G.indices S p.i
  k := Y.H.indices S Y.l
  x := q.quotientAt S p.i p.s
  d := Y.E.localDescendant S
  Z := Y.E.center
  ζ := Y.E.character χ
  U := Y.U
  D := Y.D
  J := p.descendantSlice T.arch Y.E
  R := Y.R
  components := p.components h
  basis := Y.basis
  index := Y.coordinate h
  jordan := by rw [adjoin, InnerSlice.coordinate, Equiv.apply_symm_apply]

variable {q' : GlobalCentralExtension G' Q'} {χ' : q'.globalKernel.Character}
    {T' : GeometricTests χ' S} {A' : DistributionBasis χ' S T'} {e : A'.ΔE}
    {B : StableBase A' e} {d : B.Fibre} {p : B.Representative d}
    {Y : StableBase.Term W p} {L : TestTransfer A A'}

/-- Regular comparison at a single column and stable semisimple lift.
 The same quotient functions and the same choice of ordinary coordinate
 serve for all the unipotent indices. -/
structure ColumnData (a : A.Γ) (L : TestTransfer A A') (Y : StableBase.Term W p) where
  col : Column a
  derived : DerivedSystem M
  setting : (⟨Y.H, Y.E.center, Y.E.character χ', S, Y.slice.U, Y.slice.D⟩ : GeometricSetting F)
    ∈ M.settings
  K : GlobalKGroup F
  Z : GlobalCentralTorus K
  ξ : Z.Character
  V : GeometricTests ξ S
  E : DistributionBasis ξ S V
  change : DerivedChange (derived.basis ⟨_, setting⟩ ⟨Y.l, Y.slice.descendant⟩) E
  lower : TestTransfer col.D E
  regular : RegularData col.J Y.slice.J L lower change
  unipotent : ∀ b, Y.slice.C.bEll ⟨Y.l, Y.slice.descendant⟩ b.val.val ≠ 0 → ∀ i,
    lower.image (RegularData.lowerLabel change b) = some i → col.ζ.IsUnipotentPart S i.1

namespace ColumnData

variable (P : ColumnData a L Y)

abbrev basis : DerivedBasis Y.slice.D := P.derived.basis ⟨_, P.setting⟩ ⟨Y.l, Y.slice.descendant⟩

def theta : ℂ := P.regular.r.limit

/-- Zero extension off the derived labels, used only under the stable coefficient. -/
def delta (b : ↥Y.slice.D.Δunip) : ℂ :=
  if h : b ∈ P.basis.labels then
    P.lower.entry (RegularData.lowerLabel P.change ⟨b, h⟩) P.col.index.val else 0

theorem derived_of_ne (b : ↥Y.slice.D.Δunip)
    (h : Y.slice.C.bEll ⟨Y.l, Y.slice.descendant⟩ b.val ≠ 0) : b ∈ P.basis.labels := by
  by_contra hn
  apply h
  rw [families_of_mem Y.mem P.setting]
  exact P.derived.support W ⟨_, P.setting⟩ ⟨Y.l, Y.slice.descendant⟩ b hn

theorem entry (h : ExtendedTransferStatement) (ha : A.admissibleΓ a)
    (b : ↥Y.slice.D.Δunip) (hb : Y.slice.C.bEll ⟨Y.l, Y.slice.descendant⟩ b.val ≠ 0)
    (t : ↥A'.Δ) (ht : A'.endoscopic t.val = Y.slice.R.stable b) :
    L.entry t a = P.theta * P.delta b := by
  have hd := P.derived_of_ne b hb
  have he := h P.regular P.col.R P.col.components P.col.basis P.col.index
    (P.col.jordan.symm ▸ ha) Y.slice.R ⟨b, hd⟩ t ht (P.unipotent _ hb)
  rw [P.col.jordan] at he
  rw [delta, dite_eq_left hd]
  exact he

end ColumnData
end Langlands.Stabilization.Geometric.Descent.Transfer
