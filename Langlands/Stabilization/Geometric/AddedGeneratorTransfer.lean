import Langlands.Stabilization.Geometric.AddedPairGenerators

/-! # Transfer on generators of a linear family of product rows -/
noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.Stabilization.Geometric

open CoefficientCase GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}
    {A B : CoefficientCase.{0,0,0,0} F} {Y : A.Enlargement W} {Z : B.Enlargement W}
    {M : UnramifiedLeviSplitting.{0,0,0}} {N : Finset M.Place} {l : M.endoClasses N}
    {I₀ : Type}

namespace StableLeviLabel.Presentation.PairFamily

variable {a : Presentation V W} {d : Option Y.D.ΔE}
    (P : a.PairFamily Y d I₀) (e : M.classes N ≃ A.Z.unramifiedClasses A.V W)

/-- Transfer at the selected generator pairs, in the source class coordinates. -/
def RealizesRow (l : M.endoClasses N) : Prop :=
  ∀ j, a.Y.I.stableOrbital a.added (P.target j) =
    ((M.transferVector l).embDomain e.toEmbedding).sum fun k u => u * Y.P.orbital k (P.source j)

def referenceRow (h : P.RealizesRow e l) : a.ReferenceRow Y l :=
  ReferenceRow.of_sum a e (Set.range fun j => (P.source j,P.target j)) (by
    rintro _ ⟨j,rfl⟩
    exact h j)

theorem move_realizes {V' : Finset (Place F)} {b : StableLeviLabel.{0,0,0,0} F W}
    (t : b.OriginalTest V) (u : V = V') {c : Presentation V' W} (h : (t.move u).data = c)
    (T : t.data.PairFamily Y d I₀) (ht : T.RealizesRow e l) :
    (T.move t u h).RealizesRow e l := by
  subst V' c
  exact ht

end StableLeviLabel.Presentation.PairFamily

namespace CoefficientCase.Enlargement

/-- The same source generators work at every stable index of this fibre. -/
structure LinearRows.PairData {α : Type} {a : α → StableLeviLabel.{0,0,0,0} F W}
    {image : α → Option Y.D.ΔE} {h : Y.Coverage} (U : LinearRows h a image) where
  Index : Type
  source : Index → Y.P.tests
  pairs : ∀ i, ((U.family 0).test i).data.PairFamily Y (image i) Index
  uniform : ∀ i, (pairs i).source = source

variable (hr : Y.Coverage) (hs : Y.StableTensor) (hu : A.G.toMultipleGroup.IsQuasiSplit)
    {p : A.ζ.Part W} (hp : A.ζ.IsUnipotentPart W p) (i : Y.atLevel.StableIndices p)

def directPairData (m : Y.Measures) : (directRows hr hs hu hp).PairData where
  Index := ↥(finiteHecke A.ζ (W \ A.V))
  source := Submodule.inclusion m.inclusion
  pairs j := directGenerators hr hs hu hp j m
  uniform _ := rfl

theorem direct_realizes (m : Y.Measures) (e : M.classes N ≃ A.Z.unramifiedClasses A.V W)
    (h : Y.I.transferRow (Y.present hr hs hu hp i).added =
      (M.transferVector l).embDomain e.toEmbedding) :
    ((directPairData hr hs hu hp m).pairs i).RealizesRow e l := by
  intro j
  exact (Y.I.transfer_law (Y.present hr hs hu hp i).added (Submodule.inclusion m.inclusion j)).trans
    (by rw [h]; rfl)

end CoefficientCase.Enlargement

namespace RealizedTransfer.Level.Realizes

variable {S : Setting F} {Z₀ : GlobalCentralTorus S.G} {ζ : Z₀.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {R : RealizedTransfer D c} {B₀ : R.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct R.basis B₀.basis}
    {u : P.tests} {v : Q.tests} (r : B₀.Realizes P Q u v)
    (H : R.data.matrix.LocalTransfer) (surj : Function.Surjective R.src)
    (ha : R.ProductRows) (hb : (B₀.entry P.subset).ProductRows)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ta : (R.auxiliary hR hQ hP).ToralImages) (tb : ((B₀.entry P.subset).auxiliary hR hQ hP).ToralImages)
    (I : P.Indexed) (J : Q.Indexed)
    {C : CoefficientFamilies.{0,0,0,0} D} {L : CoefficientFamilies.{0,0,0,0} E}
    {C' : CoefficientFamilies.{0,0,0,0} R.basis} {L' : CoefficientFamilies.{0,0,0,0} B₀.basis}
    (ho : (I.withCoefficients C L).Coverage) (hq : (J.withCoefficients C' L').Coverage)
    (hn : (J.withCoefficients C' L').StableTensor)
    {p : R.setup.targetCharacter.Part W} (hp : R.setup.targetCharacter.IsUnipotentPart W p)
    (i : (J.withCoefficients C' L').atLevel.StableIndices p)
    (m : (I.withCoefficients C L).Measures)
    (ht : finiteHecke R.setup.targetCharacter (W \ V) ≤ Q.tests)
    (hi : LinearIndependent ℂ (heckeOrbital P m.inclusion))

def properPairData :
    (r.properRows H surj ha hb m.inclusion ht hi hR hQ hP ta tb I J ho hq hn hp).PairData where
  Index := ∀ j, R.setup.source.Local j
  source a := (finiteLift H m.inclusion ht a).val.1
  pairs j := r.properGenerators H surj ha hb hR hQ hP ta tb I J ho hq hn hp j m ht hi
  uniform _ := rfl

theorem properRows_test (f : T.space) :
    ((r.properRows H surj ha hb m.inclusion ht hi hR hQ hP ta tb I J ho hq hn hp).family f).test i =
      (J.withCoefficients C' L').originalTest hq hn (R.auxiliary hR hQ hP).quasiSplit hp i
        ((R.linear_match H surj).choose f) := rfl

theorem proper_realizes (e : M.classes N ≃ Z₀.unramifiedClasses V W)
    (h : AddedRow P J ((J.withCoefficients C' L').present hq hn
      (R.auxiliary hR hQ hP).quasiSplit hp i).added ((M.transferVector l).embDomain e.toEmbedding)) :
    ((r.properPairData H surj ha hb hR hQ hP ta tb I J ho hq hn hp m ht hi).pairs i).RealizesRow e l :=
  fun j => h _ (finiteLift H m.inclusion ht j).property

end RealizedTransfer.Level.Realizes

namespace CoefficientSystem.Resolved.StableBlock.Common

variable {D : CoefficientSystem.{0,0,0,0} F} {X : D.Resolved}
    {U K : X.StableBlock W} {E : U.Presentations V} {G : K.Presentations V}
    (C : Common E G) (i : U.Index)
    {c : Option Y.D.ΔE} {d : Option Z.D.ΔE} {J₀ : Type}
    (T : (E.data i).PairFamily Y c J₀) (P : (G.data (C.change.matching.index i)).PairFamily Z d I₀)
    (r : I₀ → J₀)

/-- Compare the lifted added tests by ordinary orbitals in the common group. -/
def CommonOrbitals : Prop :=
  let a := C.target.data (C.left.change.matching.index i)
  ∀ j k, a.Y.P.orbital k ((C.left.tensor i).extra (T.target (r j))) =
    a.Y.P.orbital k ((C.rightTensor i).extra (P.target j))

theorem moves_of_orbitals (e : A.Z.unramifiedClasses A.V W ≃ B.Z.unramifiedClasses B.V W)
    (f : M.classes N ≃ A.Z.unramifiedClasses A.V W) (h : T.RealizesRow f l)
    (ho : ∀ j k, Y.P.orbital k (T.source (r j)) = Z.P.orbital (e k) (P.source j))
    (ht : C.CommonOrbitals i T P r) : C.MovesGenerators i (T.referenceRow f h) P e := by
  intro j
  refine ⟨(T.source (r j),T.target (r j)),⟨r j,rfl⟩,ho j,?_⟩
  let a := C.target.data (C.left.change.matching.index i)
  change a.Y.I.stableOrbital a.added ((C.left.tensor i).extra (T.target (r j))) =
    a.Y.I.stableOrbital a.added ((C.rightTensor i).extra (P.target j))
  rw [a.Y.I.transfer_law,a.Y.I.transfer_law]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun z : ℂ => (a.Y.I.transferRow a.added) k * z) (ht j k)

end CoefficientSystem.Resolved.StableBlock.Common
end Langlands.Stabilization.Geometric
