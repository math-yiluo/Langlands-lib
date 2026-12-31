import Langlands.Endoscopy.CoTempered.InitialRoute
import Langlands.Endoscopy.CoTempered.InitialComponentInduction

/-! # Index-two coordinates for the two table multiplicity comparisons -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted Aubert.General ComponentEuler
open RationalRealization RationalRealization.OppositeChart InitialComponentInduction
open SmoothRep GeneralLinear MixedProductTensor
universe t v k i g r o u
attribute [local instance] LocalGroup.identity_locallyCompactSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false

namespace InitialComponentRoute
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {m : ℕ} (P : TableLevi B E H H' m)

/-- Retain the actual subgroups and decomposition of the table Levi. -/
def standard (h : P.U ≤ (B.Y.group H).identity.toSubgroup)
    (d : IsSemidirectDecomposition (P.P.subgroupOf (B.Y.group H).identity.toSubgroup)
    (P.M.subgroupOf (B.Y.group H).identity.toSubgroup)
    (P.U.subgroupOf (B.Y.group H).identity.toSubgroup)) :
    IndexTwo.Parabolic (B.Y.group H).identity P.M :=
  ⟨P.P, P.U, P.decomp, P.closed, h, d⟩

/-- The coefficient before applying a normalized functor. -/
abbrev datum (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E)) (τ : B.S.Irr H') :=
  SmoothRep.pullback P.equiv (externalObj (Y,(B.Y.group H').model τ))

/-- Conjugation takes the first radical to the second, reflecting the GL
coordinate and acting by inner conjugation on the residual coordinate. -/
def Reflects (φ : GeneralLinear m E ≃ₜ* GeneralLinear m E)
    (U W : Subgroup (B.Y.group H).X) : Prop :=
  ∃ (w : (B.Y.group H).X) (a : ∀ x, x ∈ P.M ↔ w⁻¹ * x * w ∈ P.M) (z : (B.Y.group H').X),
    (∀ x, x ∈ W ↔ w⁻¹ * x * w ∈ U) ∧
    ∀ x, P.equiv (conjugationEquiv w a x) = (φ (P.equiv x).1, z * (P.equiv x).2 * z⁻¹)

/-- Identify the Levi packet models of the tensor and its residual dual. -/
def Labels (δ : B.Duality) [NonarchimedeanGroup (B.Y.group H).X]
    [LocallyCompactSpace P.M]
    (T : (leviGroup (B.Y.group H).identity P.M).AubertModels.{g,max (g+1) r})
    (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E)) : Prop :=
  let A := leviGroup (B.Y.group H).identity P.M
  ∀ τ : B.S.Irr H', ∃ σ : A.Irr.{g,max (g+1) r},
    Nonempty (datum P Y τ ≅ A.model σ) ∧ Nonempty (A.model (T.dual σ) ≅ datum P Y (δ.dual H' τ))

/-- The two possible Levi placements, with the coefficient models, conjugation
and the dense family for the relevant side of induction. -/
def Coordinates (δ : B.Duality) (φ : GeneralLinear m E ≃ₜ* GeneralLinear m E)
    (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E)) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  ∃ (F : Type g) (_ : Field F) (_ : ValuativeRel F) (_ : TopologicalSpace F)
    (_ : IsNonarchimedeanLocalField F)
    (_ : NonarchimedeanGroup (B.Y.group H).identity.toSubgroup) (_ : (B.Y.group H).haar.Regular)
    (A : RationalRealization F (B.Y.group H).identity.toSubgroup)
    (D : IndexTwo (B.Y.group H).identity.toSubgroup) (C : D.TerminalData A.chart.Roots)
    (_ : A.Matches C.family) (Z : CenterRanks) (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ)
    (e : κ ≃ A.chart.Roots) (I : (B.Y.group H).ExtensionSystem.{g,max (g+1) r} κ (extensionData C Z e))
    (_ : LocallyCompactSpace P.M) (h : P.U ≤ (B.Y.group H).identity.toSubgroup) (d : IsSemidirectDecomposition
      (P.P.subgroupOf (B.Y.group H).identity.toSubgroup)
      (P.M.subgroupOf (B.Y.group H).identity.toSubgroup)
      (P.U.subgroupOf (B.Y.group H).identity.toSubgroup))
    (Q : IndexTwo.Parabolic (B.Y.group H).identity P.M) (O : A.OppositeChart (standard P h d) Q),
    let R := standard P h d
    let B' := leviGroup (B.Y.group H).identity P.M
    (∀ π, δ.dual H π = I.models.dual π) ∧ CompactSpace (Induction.LeftQuotient P.P) ∧
    CompactSpace (Induction.LeftQuotient Q.P) ∧ IsClosed (P.P : Set (B.Y.group H).X) ∧
    IsClosed (Q.P : Set (B.Y.group H).X) ∧ Continuous P.decomp.projection ∧ Continuous Q.dec.projection ∧
    ((∃ hM : P.M ≤ (B.Y.group H).identity.toSubgroup, Reflects P φ Q.U P.U ∧
      Labels P δ ((O.insideLevi hM).packetModels (L := B') (fun x => hM x.property)) Y ∧
      ∀ τ, Generic.{g,r} R Q (datum P Y (δ.dual H' τ))) ∨
    (∃ (_ : LocallyCompactSpace (((B.Y.group H).identity.toSubgroup).subgroupOf P.M))
        (_ : NonarchimedeanGroup (((B.Y.group H).identity.toSubgroup).subgroupOf P.M))
        (hε : D.ε ∈ P.M) (W : (D.levi P.M hε).TerminalData O.pairLevi.chart.Roots)
        (_ : O.pairLevi.Matches W.family) (κ' : Type) (_ : Fintype κ') (_ : LinearOrder κ')
        (f : κ' ≃ O.pairLevi.chart.Roots)
        (S : B'.ExtensionSystem.{g,max (g+1) r} κ'
          (extensionData (L := B') W (Z.levi C.action.a O.exterior) f)),
      Reflects P φ P.U Q.U ∧ Labels P δ S.models Y ∧ Labels P δ S.models (SmoothRep.pullback φ Y) ∧
      ∀ τ, Generic.{g,r} R Q (datum P Y τ)))
end InitialComponentRoute

/-- The standard table induction and Jacquet comparisons in index-two coordinates. -/
def InitialComponentRouteStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {m : ℕ} (δ : B.Duality) (P : TableLevi B E H H' m)
    (φ : GeneralLinear m E ≃ₜ* GeneralLinear m E)
    (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E)),
    InitialComponentRoute.Coordinates P δ φ Y → InitialRoute.Compared δ P φ Y

end Langlands.Endoscopy.CoTempered
