import Langlands.Endoscopy.Classification.LocalAubertNegative

/-! # Compatibility of the transported negative factor with the common duality -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Parameter Parameter.LocalKind Parameter.DualPairs CoTempered
open Langlands.VirtualRepresentation.Weil
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v w i g r o a l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {R : InfinitesimalData.{u,v,w,l} B.C}
  {x y : Key K}

/-- A comparison of endoscopic factors uses the very same duality and sign as
the ambient table, after the identification of the two factor groups. -/
structure Duality.Agrees (J : B.Duality) {P Q : ECR.Parameter.{u,v,w,i} B.C}
    {L : B.S.PacketAt P} {M : B.S.PacketAt Q} (T : MixedPairing.Factor L M) : Prop where
  group_eq : Q.group = P.group
  dual : ∀ π, HEq (T.dual π) (J.dual _ π)
  sign : T.sign = J.sign _

private theorem label_cast (J : B.Duality) {G H : B.C.G}
    (e : G = H) (π : B.S.Irr G) :
    HEq (J.dual H (Equiv.cast (congrArg B.S.Irr e) π)) (J.dual G π) ∧
      J.sign H (Equiv.cast (congrArg B.S.Irr e) π) = J.sign G π := by
  cases e
  exact ⟨HEq.rfl,rfl⟩

theorem Side.mixedFactor_agrees {L M : Multiset B.C.Block}
    (source : B.Side x L) (target : B.Side y M)
    (X : B.AubertRow R target.key) (J : B.Duality)
    (align : source.key = X.swap.original)
    (hb : Function.Surjective (J.dual (B.P target.key).group))
    (hj : ∀ π, J.sign (B.P target.key).group π ^ 2 = 1)
    (hp : B.Presents X.swap.original) (ha : X.Assigned J) (hs : X.Star J) :
    J.Agrees (source.mixedFactor target X J align hb hj hp ha hs) := by
  obtain ⟨a,⟨_,_,_,_,_,P,_⟩,e⟩ := source
  obtain ⟨b,⟨_,_,_,_,_,Q,_⟩,f⟩ := target
  change B.P a = P at e
  change B.P b = Q at f
  subst P Q
  change a = X.swap.original at align
  subst a
  refine ⟨X.swap.group_eq.symm, fun π => ?_, funext fun π => ?_⟩
  · exact (label_cast J X.swap.group_eq π).1
  · exact (label_cast J X.swap.group_eq π).2

namespace Transfers.Negative
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {J : B.Duality}
    {s : A (B.P y).I} {z : A (B.P x).I}

theorem agrees (N : D.Negative R J y x s z) : J.Agrees N.factor :=
  Side.mixedFactor_agrees _ _ N.row J N.align N.onto N.square N.presents N.assigned N.star

end Transfers.Negative
end Langlands.Endoscopy.Classification.PacketTable
