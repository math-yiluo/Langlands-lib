import Langlands.Stabilization.Geometric.UnipotentOriginalTests

/-! # Families of original tests on Levi and flag positions -/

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

def StableLeviLabel.OriginalTest.move {V' : Finset (Place F)}
    (e : V = V') {a : StableLeviLabel.{0,0,0,0} F W} (s : a.OriginalTest V) :
    a.OriginalTest V' := e ▸ s

theorem StableLeviLabel.OriginalTest.move_factor {V' : Finset (Place F)}
    (e : V = V') {a : StableLeviLabel.{0,0,0,0} F W} (s : a.OriginalTest V) :
    (s.move e).factor = s.factor := s.cast_factor e

namespace CoefficientCase.Enlargement

variable {Y : A.Enlargement W} (hr : Y.Coverage) (f : A.T.space)

/-- Original-level representatives for a family of enlarged labels.
The `extra` domain permits a comparison even if the image is absent. -/
structure TestFamily {Index : Type} (a : Index → StableLeviLabel.{0,0,0,0} F W)
    (image : Index → Option Y.D.ΔE) where
  test : ∀ i, (a i).OriginalTest A.V
  extra : Set Index
  represents : ∀ i, image i ≠ none ∨ i ∈ extra →
    (hr.original f (image i)).Represents (some (test i).factor)

def directFamily (hs : Y.StableTensor) (hu : A.G.toMultipleGroup.IsQuasiSplit)
    {q : A.ζ.Part W} (hq : A.ζ.IsUnipotentPart W q) :
    TestFamily hr f (Y.atLevel.identityLabel rfl hu q hq) (fun i => some ⟨q,i.val⟩) where
  test i := Y.originalTest hr hs hu hq i f
  extra := Set.univ
  represents i _ := Y.represents_direct hr hs hu hq i f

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

/-- The same original transfer test is used on the entire proper fibre. -/
def properFamily {f : T.space} {g : R.tests.space} (hm : R.Match f g) :
    Enlargement.TestFamily ho f ((J.withCoefficients C' L').atLevel.identityLabel rfl
      (R.auxiliary hR hQ hP).quasiSplit q hp) (fun i => B.image ⟨⟨q,i.val⟩,i.property.2⟩) where
  test i := (J.withCoefficients C' L').originalTest hq hn (R.auxiliary hR hQ hP).quasiSplit hp i g
  extra := {i | let a := (J.withCoefficients C' L').present hq hn (R.auxiliary hR hQ hP).quasiSplit hp i
                R.image a.original ≠ none → AddedVisible P J a.added}
  represents i hv := by
    apply r.represents_match H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn hp i hm
    rcases hv with h | h
    · exact fun _ => ((r.image_ne_iff H hs ht hi surj ha hb hR hQ hP ta tb I J ho hq hn
        ⟨⟨⟨q,i.val⟩,i.property.2⟩,hp⟩).mp h).2
    · exact h

theorem extra_of_row {f : T.space} {g : R.tests.space} (hm : R.Match f g)
    (i : (J.withCoefficients C' L').atLevel.StableIndices q)
    {w : Z.unramifiedClasses V W →₀ ℂ} (hw : w ≠ 0)
    (he : AddedRow P J ((J.withCoefficients C' L').present hq hn
      (R.auxiliary hR hQ hP).quasiSplit hp i).added w) :
    i ∈ (r.properFamily H surj ha hb hs ht hi hR hQ hP ta tb I J ho hq hn hp hm).extra :=
  fun _ => (he.visible_iff H hs ht hi).mpr hw

end RealizedTransfer.Level.Realizes

namespace CoefficientCase

variable {R : StableLevel A p W} {f : A.T.space}

namespace StableLevel

theorem tensor_at (hs : R.StabilityInputs) : ∀ j, (R.X.atLevi j).StableTensor :=
  WithTop.recTopCoe hs.1 (fun i => (hs.2 i).1)

theorem places_at (R : StableLevel A p W) : ∀ j, (R.L.groupAt j).V = A.V :=
  WithTop.recTopCoe rfl (fun i => (R.L.levi i).places)

namespace Sources.ProductData

variable {L : R.Sources} {z : R.Position} (P : L.ProductData X z) (T : R.ConstantTerms f)

abbrev Family := Enlargement.TestFamily P.rows (T.testAt z.1) P.block.label
  (fun i => (R.X.atLevi z.1).sourceImage (L.lowerAt z.1) z.2 ⟨⟨P.part,i.val⟩,i.property.2⟩)

variable {P T}

def Family.atTest (U : P.Family T) (i : P.block.Index) : (P.block.label i).OriginalTest A.V :=
  (U.test i).move (R.places_at z.1)

theorem Family.represents_factor (U : P.Family T) (i : P.block.Index) (hi : i ∈ P.visible ∨ i ∈ U.extra) :
    (P.factor T i).Represents (some (U.atTest i).factor) := by
  unfold atTest
  rw [StableLeviLabel.OriginalTest.move_factor]
  apply U.represents
  refine hi.imp_left fun hv => ?_
  obtain ⟨x,e⟩ := ((R.X.atLevi z.1).visible_iff_image (L.lowerAt z.1) z.2 P.transfer
    ⟨⟨P.part,i.val⟩,i.property.2⟩).mp hv
  rw [e]; simp

def distinguished {j : WithTop R.L.Index} (P : L.ProductData X ⟨j,none⟩)
    (T : R.ConstantTerms f) (hs : (R.X.atLevi j).StableTensor) : P.Family T :=
  Enlargement.directFamily P.rows (T.testAt j) hs P.quasi P.identity

end Sources.ProductData
end StableLevel

namespace IdentityAuxiliaries.Sources

variable {H : A.IdentityAuxiliaries p} {K : ∀ e, StableLevel (H.aux e) (H.q e) W}
    (T : H.Matched R K f) (ht : H.TestLaws R K)
    (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)

def flagTest : ∀ (z : H.FlagPosition R K) (h : FlagData X z) (i : (flagBlock z h).Index),
    ((flagBlock z h).label i).OriginalTest A.V
  | .inl ⟨e,j⟩, h, i => StableLeviLabel.OriginalTest.move ((K e).places_at j)
      (((K e).X.atLevi j).originalTest h.rows (StableLevel.tensor_at (ht.stable e) j)
        h.quasi ((K e).partAt_unipotent j) i ((T.aux e).testAt j))
  | .inr j, h, i => StableLeviLabel.OriginalTest.move (R.places_at j)
      ((R.X.atLevi j).originalTest h.1.rows (StableLevel.tensor_at (hs h.2) j)
        h.1.quasi (R.partAt_unipotent j) i (T.base.testAt j))

theorem flag_represents (z : H.FlagPosition R K) (h : FlagData X z) (i : (flagBlock z h).Index) :
    (flagFactor T z h i).Represents (some (flagTest T ht hs z h i).factor) := by
  rcases z with ⟨e,j⟩ | j
  · rw [flagTest,StableLeviLabel.OriginalTest.move_factor]
    exact ((K e).X.atLevi j).represents_direct h.rows (StableLevel.tensor_at (ht.stable e) j)
      h.quasi ((K e).partAt_unipotent j) i ((T.aux e).testAt j)
  · rw [flagTest,StableLeviLabel.OriginalTest.move_factor]
    exact (R.X.atLevi j).represents_direct h.1.rows (StableLevel.tensor_at (hs h.2) j)
      h.1.quasi (R.partAt_unipotent j) i (T.base.testAt j)

end IdentityAuxiliaries.Sources
end CoefficientCase
end Langlands.Stabilization.Geometric
