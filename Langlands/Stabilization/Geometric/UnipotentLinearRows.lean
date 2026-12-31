import Langlands.Stabilization.Geometric.UnipotentLinearPullbacks

/-! # Linear test families on enlarged stable fibres -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open CoefficientCase GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace StableLeviLabel.OriginalTest

variable {a : StableLeviLabel.{0,0,0,0} F W} {Y Z : Type}
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    {s : Y → a.OriginalTest V}

theorem LinearFamily.comp (h : LinearFamily s) (l : Z →ₗ[ℂ] Y) :
    LinearFamily (fun z => s (l z)) := by
  obtain ⟨u,e,k,hk⟩ := h
  exact ⟨u,e,k.comp l,fun z => hk (l z)⟩

theorem LinearFamily.data_eq (h : LinearFamily s) (y z : Y) : (s y).data = (s z).data := by
  obtain ⟨u,e,k,hk⟩ := h
  rw [hk,hk]

end StableLeviLabel.OriginalTest

namespace CoefficientCase.Enlargement

variable {Y : A.Enlargement W} (hr : Y.Coverage)

/-- The extra indices and the presentations are independent of the input test. -/
structure LinearRows {Index : Type} (a : Index → StableLeviLabel.{0,0,0,0} F W)
    (image : Index → Option Y.D.ΔE) where
  family : ∀ f, TestFamily hr f a image
  linear : ∀ i, StableLeviLabel.OriginalTest.LinearFamily (fun f => (family f).test i)
  fixed : ∀ f, (family f).extra = (family 0).extra

def directRows (hs : Y.StableTensor) (hu : A.G.toMultipleGroup.IsQuasiSplit)
    {q : A.ζ.Part W} (hq : A.ζ.IsUnipotentPart W q) :
    LinearRows hr (Y.atLevel.identityLabel rfl hu q hq) (fun i => some ⟨q,i.val⟩) where
  family f := directFamily hr f hs hu hq
  linear i := Y.original_linear hr hs hu hq i LinearMap.id
  fixed _ := rfl

end CoefficientCase.Enlargement

namespace RealizedTransfer.Level.Realizes

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {R : RealizedTransfer D c} {B : R.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct R.basis B.basis}
    {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v)
    (H : R.data.matrix.LocalTransfer) (surj : Function.Surjective R.src)
    (ha : R.ProductRows) (hb : (B.entry P.subset).ProductRows)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests) (ht : finiteHecke R.setup.targetCharacter (W \ V) ≤ Q.tests)
    (hi : LinearIndependent ℂ (heckeOrbital P hs))
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ta : (R.auxiliary hR hQ hP).ToralImages) (tb : ((B.entry P.subset).auxiliary hR hQ hP).ToralImages)
    (I : P.Indexed) (J : Q.Indexed)
    {C : CoefficientFamilies.{0,0,0,0} D} {L : CoefficientFamilies.{0,0,0,0} E}
    {C' : CoefficientFamilies.{0,0,0,0} R.basis} {L' : CoefficientFamilies.{0,0,0,0} B.basis}
    (ho : (I.withCoefficients C L).Coverage) (hq : (J.withCoefficients C' L').Coverage)
    (hn : (J.withCoefficients C' L').StableTensor)
    {q : R.setup.targetCharacter.Part W} (hp : R.setup.targetCharacter.IsUnipotentPart W q)

/-- Choose the original transfer once, independently of the enlarged stable label. -/
def properRows :
    Enlargement.LinearRows ho ((J.withCoefficients C' L').atLevel.identityLabel rfl
      (R.auxiliary hR hQ hP).quasiSplit q hp) (fun i => B.image ⟨⟨q,i.val⟩,i.property.2⟩) where
  family f := r.properFamily H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn hp
    ((R.linear_match H surj).choose_spec f)
  linear i := (J.withCoefficients C' L').original_linear hq hn
    (R.auxiliary hR hQ hP).quasiSplit hp i (R.linear_match H surj).choose
  fixed _ := rfl

theorem properRows_extra (i : (J.withCoefficients C' L').atLevel.StableIndices q) :
    i ∈ ((r.properRows H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn hp).family 0).extra ↔
    let a := (J.withCoefficients C' L').present hq hn (R.auxiliary hR hQ hP).quasiSplit hp i
    R.image a.original ≠ none → AddedVisible P J a.added := Iff.rfl

theorem properRows_of_row (i : (J.withCoefficients C' L').atLevel.StableIndices q)
    {w : Z.unramifiedClasses V W →₀ ℂ} (hw : w ≠ 0)
    (he : AddedRow P J ((J.withCoefficients C' L').present hq hn
      (R.auxiliary hR hQ hP).quasiSplit hp i).added w) :
    i ∈ ((r.properRows H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn hp).family 0).extra :=
  r.extra_of_row H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn hp
    ((R.linear_match H surj).choose_spec 0) i hw he

end RealizedTransfer.Level.Realizes

namespace CoefficientCase.StableLevel.Sources.ProductData

variable {R : StableLevel A p W} {L : R.Sources} {z : R.Position}

abbrev Rows (P : L.ProductData X z) :=
  Enlargement.LinearRows P.rows P.block.label
    (fun i => (R.X.atLevi z.1).sourceImage (L.lowerAt z.1) z.2 ⟨⟨P.part,i.val⟩,i.property.2⟩)

def distinguishedRows {j : WithTop R.L.Index} (P : L.ProductData X ⟨j,none⟩)
    (hs : (R.X.atLevi j).StableTensor) : P.Rows :=
  Enlargement.directRows P.rows hs P.quasi P.identity

variable {P : L.ProductData X z} (U : P.Rows) (r : R.Restriction)

def applyRows (f : A.T.space) : P.Family (r.terms f) :=
  U.family ((r.terms f).testAt z.1)

theorem applyRows_linear (i : P.block.Index) :
    StableLeviLabel.OriginalTest.LinearFamily (fun f => (applyRows U r f).atTest i) := by
  have e : (fun f => (applyRows U r f).atTest i) =
      fun f => ((U.family (r.atLevi z.1 f)).test i).move (R.places_at z.1) := by
    funext f
    exact congrArg (fun y => ((U.family y).test i).move (R.places_at z.1)) (r.testAt f z.1)
  rw [e]
  exact ((U.linear i).comp (r.atLevi z.1)).move (R.places_at z.1)

theorem applyRows_extra (f : A.T.space) : (applyRows U r f).extra = (U.family 0).extra :=
  U.fixed _

def rowPresentations : P.block.Presentations A.V :=
  CoefficientSystem.Resolved.StableBlock.Presentations.ofTests
    (fun i => ((U.family 0).test i).move (R.places_at z.1))

theorem applyRows_data (f : A.T.space) (i : P.block.Index) :
    ((applyRows U r f).atTest i).data = (rowPresentations U).data i :=
  StableLeviLabel.OriginalTest.move_data _ _ _ ((U.linear i).data_eq _ _)

end CoefficientCase.StableLevel.Sources.ProductData

end Langlands.Stabilization.Geometric
