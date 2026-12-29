import Langlands.Stabilization.Geometric.UnipotentAddedRows
import Langlands.Stabilization.Geometric.UnipotentTensorPullback

/-! # Simultaneous original tests for the enlarged stable labels -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed
variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V W : Finset (Place F)}

namespace StableLeviLabel

/-- A test at the original places on a presentation of the specified
stable elliptic label. -/
structure OriginalTest (a : StableLeviLabel.{0,0,0,0} F W) (V : Finset (Place F)) where
  data : Presentation V W
  label : data.label = a
  test : data.T.space

namespace OriginalTest

variable {a b : StableLeviLabel.{0,0,0,0} F W} (s : a.OriginalTest V) (t : b.OriginalTest V)

def factor : StableFactor F := s.data.representative s.test

/-- The two original tests agree modulo stable nullity after pullback
to a common presentation. -/
def Agree : Prop :=
  ∃ (c : Presentation V W) (P : s.data.TensorChange c) (Q : t.data.TensorChange c),
    P.old.test s.test - Q.old.test t.test ∈ c.D.stablyNull

variable {s t}

theorem Agree.compared (h : s.Agree t) {x y : OriginalFactor F}
    (hx : x.Represents (some s.factor)) (hy : y.Represents (some t.factor)) : x.Compared y := by
  obtain ⟨c,P,Q,he⟩ := h
  let z := c.rows.original (Q.old.test t.test) (some c.d.val.val)
  have hz : z.Represents (some (c.representative (Q.old.test t.test))) :=
    c.rows.direct c.stable c.d _
  exact (P.compared hx hz he).trans (Q.compared hy hz (by simp)).symm

theorem cast_factor {V' : Finset (Place F)} (h : V = V') (s : a.OriginalTest V) :
    (h ▸ s : a.OriginalTest V').factor = s.factor := by subst V'; rfl

end OriginalTest
end StableLeviLabel

namespace CoefficientCase.Enlargement

variable {A : CoefficientCase.{0,0,0,0} F} (Y : A.Enlargement W) (hr : Y.Coverage)
    (hs : Y.StableTensor) (hu : A.G.toMultipleGroup.IsQuasiSplit)
    {p : A.ζ.Part W} (hp : A.ζ.IsUnipotentPart W p) (i : Y.atLevel.StableIndices p)
    (f : A.T.space)

def originalTest : (Y.atLevel.identityLabel rfl hu p hp i).OriginalTest A.V :=
  ⟨Y.present hr hs hu hp i,rfl,f⟩

theorem represents_direct : (hr.original f (some ⟨p,i.val⟩)).Represents
    (some (Y.originalTest hr hs hu hp i f).factor) :=
  hr.direct hs ⟨⟨⟨p,i.val⟩,i.property.2⟩,hp⟩ f

end CoefficientCase.Enlargement

namespace RealizedTransfer

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c}
    (H : A.data.matrix.LocalTransfer) (surj : Function.Surjective A.src)

omit [DecidableEq (Place F)] in
include H surj in
theorem finite_matching (f : T.space) : ∃ g, A.Match f g := by
  obtain ⟨x,y,he,hxy⟩ := A.finite_match H surj f
  exact ⟨A.tgt y,x,y,he,⟨A.good,A.data.matrix.family.finitePairs_match hxy⟩,by simp⟩

namespace Level.Realizes

variable {B : A.Level E} {P : GlobalCentralTorus.UnramifiedProduct D E}
    {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}
    {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v)
    (ha : A.ProductRows) (hb : (B.entry P.subset).ProductRows)
    (hs : finiteHecke ζ (W \ V) ≤ P.tests) (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)
    (hi : LinearIndependent ℂ (heckeOrbital P hs))
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ta : (A.auxiliary hR hQ hP).ToralImages) (tb : ((B.entry P.subset).auxiliary hR hQ hP).ToralImages)
    (I : P.Indexed) (J : Q.Indexed)
    {C : CoefficientFamilies.{0,0,0,0} D} {L : CoefficientFamilies.{0,0,0,0} E}
    {C' : CoefficientFamilies.{0,0,0,0} A.basis} {L' : CoefficientFamilies.{0,0,0,0} B.basis}
    (ho : (I.withCoefficients C L).Coverage) (hq : (J.withCoefficients C' L').Coverage)
    (hn : (J.withCoefficients C' L').StableTensor)
    {p : A.setup.targetCharacter.Part W} (hp : A.setup.targetCharacter.IsUnipotentPart W p)
    (i : (J.withCoefficients C' L').atLevel.StableIndices p)

include r H surj ha hb ht hi ta tb in
theorem represents_match {f : T.space} {g : A.tests.space} (hm : A.Match f g)
    (hv : let a := (J.withCoefficients C' L').present hq hn (A.auxiliary hR hQ hP).quasiSplit hp i
          A.image a.original ≠ none → AddedVisible P J a.added) :
    (ho.original f (B.image ⟨⟨p,i.val⟩,i.property.2⟩)).Represents
      (some ((J.withCoefficients C' L').originalTest hq hn (A.auxiliary hR hQ hP).quasiSplit hp i g).factor) := by
  let d : {d : ↥B.basis.Δ // A.setup.targetCharacter.IsUnipotentPart W d.val.1} :=
    ⟨⟨⟨p,i.val⟩,i.property.2⟩,hp⟩
  have e : A.image (hq.projectStable hn d).1.val = ho.restrictImage (B.image d.val) := by
    by_cases he : A.image (hq.projectStable hn d).1.val = none
    · have hx : B.image d.val = none := not_ne_iff.mp fun h =>
        ((r.image_ne_iff H hs ht hi surj ha hb hR hQ hP ta tb I J ho hq hn d).mp h).1 he
      rw [he,hx]; rfl
    · exact (r.restrict_image H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn d (.inr (hv he))).1
  change (ho.original f (B.image d.val)).Represents _
  unfold CoefficientCase.Enlargement.Coverage.original
  rw [← e]
  exact OriginalFactor.Represents.transfer (A := ⟨S.G,Z,ζ,V,T,D⟩) (A.auxiliary hR hQ hP)
    (A.finite_basis H ha hR hQ hP) hm (hq.projectStable hn d).1.val
      (by change g - g ∈ A.basis.stablyNull; simp)

include r H surj ha hb ht hi ta tb in
/-- One match projects every label whose original image is absent or
whose added factor is detected. In particular this covers every
label having an enlarged image. -/
theorem simultaneous_tests (f : T.space) :
    ∃ g, A.Match f g ∧ ∀ (p : A.setup.targetCharacter.Part W)
      (hp : A.setup.targetCharacter.IsUnipotentPart W p)
      (i : (J.withCoefficients C' L').atLevel.StableIndices p),
      let a := (J.withCoefficients C' L').present hq hn (A.auxiliary hR hQ hP).quasiSplit hp i
      (B.image a.d.val ≠ none ∨ (A.image a.original ≠ none → AddedVisible P J a.added)) →
      (ho.original f (B.image a.d.val)).Represents (some (a.representative g)) := by
  obtain ⟨g,hm⟩ := finite_matching H surj f
  refine ⟨g,hm,?_⟩
  intro p hp i a hv
  apply r.represents_match H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn hp i hm
  rcases hv with h | h
  · exact fun _ => ((r.image_ne_iff H hs ht hi surj ha hb hR hQ hP ta tb I J ho hq hn a.d).mp h).2
  · exact h

end Level.Realizes
end RealizedTransfer
end Langlands.Stabilization.Geometric
