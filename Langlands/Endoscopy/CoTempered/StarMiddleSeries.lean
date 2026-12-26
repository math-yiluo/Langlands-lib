import Langlands.Endoscopy.CoTempered.StarSeriesRefinement

/-! # The simple factors of the middle term in the cuspidal geometric lemma -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient StarGeometricProjection MixedProductTensor
universe t v k i g r o u

namespace TableLevi
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {n : ℕ} (L : TableLevi B E H H' n)

/-- Tensor with a fixed general linear representation in the coordinates of `L`. -/
def tensorLeft (Z : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) :
    SmoothRep.{0,g,r} ℂ (B.Y.group H').X ⥤ SmoothRep.{0,g,r} ℂ L.M :=
  ((Functor.const _).obj Z).prod' (𝟭 _) ⋙ externalFunctor ⋙
    pullbackFunctor L.equiv.toMonoidHom L.equiv.continuous

end TableLevi

/-- Apply the middle functor to the lower Jacquet module. Its effect on the
listed simple factors and the composition series of the lower inductions
suffice to specify the resulting composition series up to permutation. -/
def StarMiddleSeriesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' M : B.C.G} {n m : ℕ} (L : TableLevi B E H H' n) (P : TableLevi B E H' M n)
    (F : SmoothRep.{0,g,max g r} ℂ P.M ⥤ SmoothRep.{0,g,max g r} ℂ L.M)
    [F.PreservesZeroMorphisms] (Y : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
    (τ : B.S.Irr H') (Z : Fin m → SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
    (q : Fin m → B.S.Irr M) (b : Fin m → ℕ) (a : ∀ j, Fin (b j) → B.S.Irr H'),
    Derivative.Mirabolic.MapsShortExactIntertwiners F →
    (∀ j, (Z j).IsIrreducible) →
    (∀ j, Nonempty ((F.obj ((P.tensorLeft (Z j)).obj ((B.Y.group M).model (q j)))).representation.Equiv
      (tensor L (Z j) (P.induced Y (q j))))) →
    ListsFactors (jacquet P ((B.Y.group H').model τ)).obj
      (fun j => Rep.of (tensor P (Z j) ((B.Y.group M).model (q j)))) →
    (∀ j, ListsFactors (P.induced Y (q j)).obj (fun k => ((B.Y.group H').model (a j k)).obj)) →
    ListsFactors (F.obj (jacquet P ((B.Y.group H').model τ))).obj
      (fun x : Σ j, Fin (b j) => Rep.of (tensor L (Z x.1) ((B.Y.group H').model (a x.1 x.2))))

end Langlands.Endoscopy.CoTempered
