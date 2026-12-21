import Langlands.Endoscopy.CoTempered.TerminalImages
import Langlands.Endoscopy.CoTempered.TerminalComparison

/-! # Terminal functors at the inducing occurrences of a packet -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted
universe u v w i g r o a l z

namespace TerminalAction

/-- A comparison up to the quotient character suffices when the target has
two supports exchanged by the other component. -/
def Total {G : Type g} [Group G] {V W : Type r} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ G W) (ρ : Representation ℂ G V) : Prop :=
  Nonempty (τ.Equiv ρ) ∨ ∃ (H : Subgroup G) (D : IndexTwo H),
    Nonempty (D.Support ρ) ∧ Nonempty (τ.Equiv (twist D.character ρ))

/-- Naturality on the restriction and the equation at the other component.
The quotient character is allowed precisely in the two-support alternative. -/
def Outside {G : Type g} [Group G] [TopologicalSpace G]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {T : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,z} ρ A σ T) (hs : IsSmooth σ)
    (F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,r} ℂ G) : Prop :=
  let X := F.obj (SmoothRep.of _ hs)
  ∃ (H : Subgroup G) (D : IndexTwo H) (L : M.TerminalComparison hs F) (χ : G →* ℂˣ),
    H ≤ M.restrict.range ∧ (χ = 1 ∨ (χ = D.character ∧ Nonempty (D.Support ρ))) ∧
    ∀ x : X, L.comparison (X.representation D.ε x) = (χ D.ε : ℂ) • ρ D.ε (L.comparison x)

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K}
    {T : PacketTable.Transfers.{u,v,w,i,g,max g r,o,a} B}
    {I : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow I x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)

set_option maxHeartbeats 1600000 in
/-- At a fixed inducing occurrence the functor must agree with the assigned
terminal model on every irreducible embedding into the old induction.
The functor is allowed to depend on the occurrence. -/
def Induces (h : q.residual = Y.swap.original)
    (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ) : Prop :=
  let L := B.group x
  let L' := B.group X.swap.original
  let a := B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm)
  ∃ M : L.AubertModels.{g,max g r}, M.dual = J.dual (B.P x).group ∧
    ∀ d : (B.packet q.residual).Occ,
      let σ := R.ind q ((B.packet q.residual).toSupport d)
      let ρ := R.ind p ((B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d)))
      ∃ (e : L.X ≃ₜ* L'.X) (F : SmoothRep.{0,g,max g r} ℂ L.X ⥤ SmoothRep.{0,g,max g r} ℂ L.X)
        (s : IsSmooth σ), F.Additive ∧
        (∀ π : B.S.Irr (B.P X.swap.original).group,
          ∀ j : (L'.model π).representation.IntertwiningMap σ, Function.Injective j →
            Nonempty ((F.obj (SmoothRep.pullback e (L'.model π))).representation.Equiv
              (M.sharp (show B.S.Irr (B.P x).group from a ▸ π)).representation)) ∧
        Total (F.obj (SmoothRep.pullback e (SmoothRep.of σ s))).representation ρ

end TerminalAction

open TerminalAction

/-- The outside equation gives both a total comparison and descent of
endomorphisms. Total comparisons at each occurrence suffice for all splittings. -/
def TerminalActionStatement : Prop :=
  (∀ {G : Type g} [Group G] [TopologicalSpace G]
    {V W : Type (max g r)} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {T : σ.IntertwiningMap σ}
    (M : AubertModel.{g,max g r,z} ρ A σ T) (hs : IsSmooth σ)
    (F : SmoothRep.{0,g,max g r} ℂ G ⥤ SmoothRep.{0,g,max g r} ℂ G), M.Q.IsStableUnderRetracts →
    Outside M hs F → M.FullEndomorphisms ∧ Total (F.obj (SmoothRep.of _ hs)).representation ρ) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K}
    {T : PacketTable.Transfers.{u,v,w,i,g,max g r,o,a} B}
    {I : InfinitesimalData.{u,v,w,l} B.C} {x : Key K}
    (X : B.AubertRow I x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ),
    TerminalAction.Induces X J p Y q R h e₀ →
    ∀ Nt, ∀ St : R.Splitting q Nt, InductionImages X J p Y q R h e₀ Nt St

end Langlands.Endoscopy.CoTempered
