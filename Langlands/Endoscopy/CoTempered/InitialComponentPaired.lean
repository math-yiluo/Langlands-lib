import Langlands.Endoscopy.CoTempered.InitialComponentFaces
import Langlands.Endoscopy.CoTempered.InitialComponentInput
import Langlands.Endoscopy.CoTempered.InitialComponentRoute

/-! # Tensor labels for a Levi meeting both components -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear Aubert.Twisted ComponentEuler
open RationalRealization RationalRealization.OppositeChart InitialComponentFaces
open scoped CategoryTheory.MonObj
universe t v k i g r o u
attribute [local instance] LocalGroup.identity_locallyCompactSpace LocalGroup.identityHaar_isHaarMeasure
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false

/-- Matched rational extensions on a Levi and a residual group identify the
original and dual tensor labels for a supercuspidal general linear factor. -/
def InitialComponentPairedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H H' : B.C.G} {m : ℕ} (δ : B.Duality) (P : TableLevi B E H H' m)
    [NonarchimedeanGroup (B.Y.group H).X] [LocallyCompactSpace P.M]
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    (a : G ≃ₜ* GeneralLinear m E),
    let L := leviGroup (B.Y.group H).identity P.M
    let N := B.Y.group H'
    ∀ [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup] [NonarchimedeanGroup N.identity.toSubgroup]
      (T : RationalRealization F L.identity.toSubgroup) (S : RationalRealization F N.identity.toSubgroup)
      {D : IndexTwo L.identity.toSubgroup} {D' : IndexTwo N.identity.toSubgroup}
      (C : D.TerminalData T.chart.Roots) (R : D'.TerminalData S.chart.Roots),
      T.Matches C.family → S.Matches R.family →
      ∀ (Z W : CenterRanks) {ι₀ κ : Type} [Fintype ι₀] [LinearOrder ι₀] [Fintype κ] [LinearOrder κ]
        (b : ι₀ ≃ T.chart.Roots) (c : κ ≃ S.chart.Roots)
        (I : L.ExtensionSystem.{g,max (g+1) r} ι₀ (extensionData C Z b))
        (J : N.ExtensionSystem.{g,max (g+1) r} κ (extensionData R W c))
        (e : L.X ≃ₜ* G × N.X) (j : S.chart.Roots ↪ T.chart.Roots),
        Z.total - Z.fixed = W.total - W.fixed → (∀ τ, δ.dual H' τ = J.models.dual τ) →
        (∀ x, P.equiv x = (a (e x).1,(e x).2)) → Shape C R e j →
        (∀ u, (¬ ∃ s : Finset S.chart.Roots, s.map j = u) → ∃ (U : Subgroup G)
          (M : BlockShape m) (z : GeneralLinear m E), M.parabolic E ≠ ⊤ ∧
          U.map a.toMonoidHom = M.conjugateUnipotent z ∧
          ∀ w : U, ∃ x : L.identity.toSubgroup, x ∈ C.U u ∧ e x = ((w : G),1)) →
        ∀ Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E), Y.IsIrreducible →
        IsSupercuspidal Y.representation → InitialComponentRoute.Labels P δ I.models Y

end Langlands.Endoscopy.CoTempered
