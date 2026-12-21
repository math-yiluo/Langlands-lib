import Langlands.Endoscopy.CoTempered.DualSplitting
import Langlands.Endoscopy.CoTempered.RationalAubertDualIso

/-! # Full-group Aubert actions on induced representations and their summands -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u v w i g r o a l

/-- A single additive functor on the finite-length category of a full group,
with the prescribed effect on the models of irreducible labels. -/
structure FullAction (L : LocalGroup.{g}) (dual : L.Irr.{g,r} → L.Irr.{g,r}) where
  D : (SmoothRep.finiteLengthProperty.{g,r} L.X).FullSubcategory ⥤
    (SmoothRep.finiteLengthProperty.{g,r} L.X).FullSubcategory
  [additive : D.Additive]
  models : ∀ π, Nonempty ((D.obj ⟨L.model π, LocalGroup.ConnectedSystem.length π⟩).obj ≅
    L.model (dual π))

attribute [instance] FullAction.additive

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The rational action for a connected chart. -/
def RationalRealization.fullAction {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{g}} (R : RationalRealization F L.X)
    (hc : ∀ x, x ∈ L.identity) :
    FullAction.{g,max (g+1) r} L ((R.packetModels hc).dual) where
  D := RationalRealization.aubertAction.{g,r} R
  models π := ⟨RationalRealization.packetModelIso.{g,r} R hc π⟩

namespace FullAction
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K}
    {J : B.Duality} {H H' : B.C.G}

/-- View the action on a source group identified with the given group by
equality of their catalog indices. -/
def along (A : FullAction (B.Y.group H) (J.dual H)) (e : H' = H) :
    (SmoothRep.finiteLengthProperty.{g,max g r} (B.Y.group H').X).FullSubcategory ⥤
      SmoothRep.{0,g,max g r} ℂ (B.Y.group H).X := by
  subst H'
  exact A.D ⋙ (SmoothRep.finiteLengthProperty _).ι

variable {T : PacketTable.Transfers.{u,v,w,i,g,max g r,o,a} B}
    {F : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow F x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow F p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)

/-- The duality comparison on whole inductions. It is independent of their
decompositions, the counting data and the normalizations of self-intertwiners. -/
def Induces (h : q.residual = Y.swap.original)
    (A : FullAction (B.group x) (J.dual (B.P x).group))
    (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ) : Prop :=
  let e := B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm)
  ∀ d : (B.packet q.residual).Occ,
    let σ := R.ind q ((B.packet q.residual).toSupport d)
    let ρ := R.ind p ((B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d)))
    ∃ s : IsSmooth σ, ∃ m : (SmoothRep.of _ s).HasFiniteLength,
      Nonempty (((along (J := J) A e).obj ⟨SmoothRep.of _ s, m⟩).representation.Equiv ρ)

end FullAction

/-- The action on irreducibles and the comparison on whole inductions give
the images of every splitting with the packet's occurrence correspondence. -/
def FullActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K}
    {T : PacketTable.Transfers.{u,v,w,i,g,max g r,o,a} B}
    {F : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow F x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow F p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (A : FullAction (B.group x) (J.dual (B.P x).group))
    (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ),
    FullAction.Induces X J p Y q R h A e₀ →
    ∀ Nt, ∀ St : R.Splitting q Nt, InductionImages X J p Y q R h e₀ Nt St

end Langlands.Endoscopy.CoTempered
