import Langlands.Endoscopy.CoTempered.FlagAdjunction
import Langlands.Endoscopy.CoTempered.FlagPositive
import Langlands.Endoscopy.CoTempered.FlagPiece

/-! # The opposite Jacquet calculation for the selected standard summand -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General Aubert.General.RationalPointFamily
open Mixed.FlagTorus Langlands.Endoscopy.Classification
universe u v i o l t
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

section
attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- A positive presentation on the actual rational group. The indices keep
the subgroup and the entire inducing object fixed when the local group is
viewed through its packet coordinates. -/
inductive PositiveFlag : {H : Type u} → [Group H] → [TopologicalSpace H] →
    (Q : Parabolic H) → Subgroup H → SmoothRep.{0,u,max u v} ℂ Q.M → Type (max (u+2) (v+1)) where
  | rational {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
      [IsNonarchimedeanLocalField k]
      {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
      (hG : IsConnectedReductive G) (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
      {B : SmoothRep.{0,u,max u v} ℂ (pointFlag hG χ).M}
      (D : Support.Positive hG (pointFlag hG χ).P (pointFlag hG χ).M (pointFlag hG χ).N
        (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).rationalPoints B) :
      PositiveFlag (pointFlag hG χ) (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).rationalPoints B

/-- The same opposite decomposition gives both the right adjoint and the
support filtration. -/
theorem PositiveFlag.adjoint {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {Q : Parabolic H} {R : Subgroup H}
    {B : SmoothRep.{0,u,max u v} ℂ Q.M} (D : PositiveFlag.{u,v} Q R B)
    (T : SmoothRep.{0,u,max u v} ℂ Q.M) (hi : T.IsIrreducible)
    (shape : Nonempty (B.representation.Equiv T.representation) ∨
      ∃ U : Rep.{max u v} ℂ Q.M, U.ρ.IsIrreducible ∧ ¬Nonempty (U.ρ.Equiv T.representation) ∧
        Nonempty (B.representation.Equiv (T.representation.prod U.ρ)))
    (inc : T.representation.IntertwiningMap B.representation) (hin : Function.Injective inc) :
    ∃ (P' : Subgroup H) (op : IsSemidirectDecomposition P' Q.M R) (hR : IsClosed (R : Set H)),
      let I := normalizedInductionFunctor.{u,max u v} Q.split Q.closed
      let J := jacquetFunctor.{u,max u v} op hR
      Nonempty (I ⊣ J) ∧ SeparatedJacquetPieces (J.obj (I.obj B)).obj T.obj := by
  cases D with
  | rational hG χ d =>
    let op := opposite_split hG χ
    let hc := (pointFlag hG (Dynamic.inverseCocharacter χ)).closed
    refine ⟨_, op, hc, point_adjunction.{u,v} hG χ, ?_⟩
    exact d.separated (pointFlag hG χ).split (pointFlag hG χ).closed op hc T hi shape inc hin

end

namespace SortedModel.Refined
variable {X : StarData.{t,u,max u v,i,o}} [NonarchimedeanGroup X.G]
  {Λ : Type l} {S : StandardModules.{u,max u v,l} Λ} {ρ : Λ} {H : HNTRealization X S ρ}
  {middle : StarMiddle H} {Q : Parabolic X.G} (C : middle.model.Refined Q)

/-- The positive flag and the residual rank-one calculation suffice for
every paired action on the same sorted model. -/
theorem jacquet {R : Subgroup X.G}
    (positive : PositiveFlag.{u,v} Q R (C.S.inside C.π)) (hP : X.std.P = Q.P)
    (odd : ¬Even X.b → repLength middle.Y.representation ≤ 2 ∧
      HasJordanHolderMultiplicity middle.Y.obj X.τ.obj 1)
    (D : middle.model.Decomposition) (F : Column middle.model.P₂ X.I)
    (paired : X.I.act.IntertwiningMap X.I.act) :
    (D.maps F paired).JacquetData Q R := by
  have hs : Function.LeftInverse (SmoothRep.hom C.p) (SmoothRep.hom C.j) := fun x =>
    congrArg (fun f : C.T ⟶ C.T => SmoothRep.hom f x) C.split
  obtain ⟨P',op,hR,adj,sep⟩ := positive.adjoint C.T C.inducing_irreducible
    (C.identity_piece odd) (SmoothRep.hom C.j) hs.injective
  exact C.jacquet_of_separation op hR hP adj sep D F paired

end SortedModel.Refined
end Langlands.Endoscopy.CoTempered.MainDiagram
