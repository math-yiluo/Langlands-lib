import Langlands.Endoscopy.CoTempered.InitialComponentRoute

/-! # Tensor labels for a Levi contained in the identity subgroup -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification GeneralLinear InitialProduct
open RationalRealization RationalRealization.OppositeChart
open scoped Classical CategoryTheory.MonObj
universe t v k i g r o u
set_option maxHeartbeats 3000000

/-- A product chart on the connected Levi identifies both tensor labels needed for
opposite induction and Jacquet restriction at a supercuspidal general linear factor. -/
def InitialComponentProductStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H H' : B.C.G} {m : ℕ} (δ : B.Duality) (P : TableLevi B E H H' m)
    [NonarchimedeanGroup (B.Y.group H).X] [LocallyCompactSpace P.M]
    (hM : P.M ≤ (B.Y.group H).identity.toSubgroup) (D : RationalRealization F P.M)
    (C R : LocalGroup.RationalChart F) (a : C.X ≃ₜ* GeneralLinear m E)
    (b : R.X ≃ₜ* (B.Y.group H').X) (hc : ∀ x, x ∈ (B.Y.group H').identity)
    (q : D.chart.X ≃ₜ* (C.X × R.X)) (s : Finset D.chart.Roots ≃ Finset C.Roots × Finset R.Roots),
    Splits (InitialProduct.standard.{g,r} C) (InitialProduct.standard.{g,r} R) (InitialProduct.standard.{g,r} D.chart) q s →
    (∀ x, P.equiv (D.equiv x) = (a (q x).1, b (q x).2)) →
    InitialLinear.BlockRadicals C a → (∀ τ, δ.dual H' τ = (R.atGroup b hc).dual τ) →
    ∀ Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E), Y.IsIrreducible →
    IsSupercuspidal Y.representation →
    InitialComponentRoute.Labels P δ (D.packetModels (L := leviGroup (B.Y.group H).identity P.M)
      (fun x => hM x.property)) Y

end Langlands.Endoscopy.CoTempered
