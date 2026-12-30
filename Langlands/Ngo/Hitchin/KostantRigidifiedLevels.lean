import Langlands.Ngo.Hitchin.PointedStratumDefect
import Langlands.Ngo.Hitchin.ComponentFrameLevel
import Langlands.Ngo.Hitchin.TwistedStabilizer
import Langlands.Ngo.Hitchin.PointedAnisotropic
import Langlands.Ngo.Hitchin.FixedTorusSections
import Langlands.Ngo.CameralTwistedComparison
import Langlands.Ngo.PinnedCentralizer

import Langlands.Ngo.Support.DeltaRegularity

/-! # Rigidified levels on the pointed Kostant chart -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
universe u v w
namespace Langlands.Ngo.Hitchin
open Langlands.AbelianScheme Langlands.Ngo.Support
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.Lie
open Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits (pullback)
open scoped Langlands.Ngo.Local
attribute [local instance] finite_weylGroup
set_option maxRecDepth 3000
set_option maxHeartbeats 950000


/-- Compute the affine dimension of the given rigidified presentation on the
full pointed chart, testing the fixed subgroup on the image of each pullback. -/
def KostantRigidifiedLevelsStatement : Prop :=
  UnframedPicardPremise.{u} → NeutralNormPropernessPremise.{u,u,u,max w u v} →
  ∀ (k₀ : Type u) [Field k₀] (X₀ : Over (Spec (CommRingCat.of k₀)))
    [SmoothOfRelativeDimension 1 X₀.hom] [IsProper X₀.hom] [GeometricallyConnected X₀.hom]
    (D : LineBundle X₀.left) {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {I : Type w} [Finite I] {N : Type u} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (R : RootDatum I M N) [R.IsReduced]
    (G : GroupScheme (Spec (CommRingCat.of k₀))) [IsAffineHom G.X.hom]
    (pin : SplitPinning G) (eR : RootPairing.Equiv pin.rootDatum R), GoodCharacteristic k₀ pin.base →
    ∀ {Θ : Type v} [Group Θ] [Finite Θ] (τ : EtaleRightTorsor X₀.left Θ) (α : Θ →* R.Aut)
      (ha : PreservesPinningBase pin eR α),
    ∃ (P₀ : Over X₀.left) (_ : IsFinite P₀.hom) (_ : Etale P₀.hom) (_ : Surjective P₀.hom)
      (s : τ.F.obj (op P₀)) (hs : ∀ V : Over X₀.left, Function.Bijective fun t : V ⟶ P₀ =>
        τ.F.map t.op s)
      (U : ToralTwist X₀.hom τ α) (W : U.Weyl)
      (B : TwistedGroup τ (((GroupScheme.baseChange X₀.hom).mapAut G).comp
        (pinnedGroupAction pin eR ha)))
      (V : RelativeVector G) (V' : RelativeVector ((GroupScheme.baseChange X₀.hom).obj G))
      (V'' : RelativeVector B.bundle)
      (χ : vectorScheme G ⟶ toralBase k₀ pin.rootDatum)
      (ε : toralBase k₀ pin.rootDatum ⟶ vectorScheme G)
      (K : ToralTwist.KostantPair pin eR U B V V' V'' χ ε)
      (j : (GroupScheme.baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
        universalCentralizer (adjointAction G))
      (C : K.Centralizer (β := pinnedDatumAction pin eR ha) j),
    let E := C.base
    let C₀ := E.twistedBase D
    let rs₀ := E.twistedRegular D
    let π₀ := E.twistedCover D
    let Z₀ := W.deckSections s hs
    let σ₀ := W.twistedAction E D
    let Jc := C.J
    let σc := Dilation.ofGm C.scaling
    let hc : GroupDilation Jc.toGrp (.ofGm E.baseAction) σc :=
      StabilizerEvaluation.groupDilation C.scaling_spec
    let J₀ := hc.commGroup (scalarTwist σc D) (scalarTwist (.ofGm E.baseAction) D)
    ∃ (ev : Cameral.Evaluation U Jc.toGrp) (_ : K.IsCameralEvaluation ev)
      (_ : ev.IsRoot) (_ : ev.Regular),
    ∃ (A₀ : Over (Spec (CommRingCat.of k₀))) (e₀ : (schemeYoneda _).obj A₀ ≅ base X₀ C₀)
      (_ : LocallyOfFiniteType A₀.hom) (_ : QuasiCompact A₀.hom)
      (_ : Smooth J₀.X.hom) (_ : IsAffineHom J₀.X.hom),
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k₀))
      (X : Over (Spec (CommRingCat.of k)))
      [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom], StacksIsProjective X.hom →
    ∀ (q : X.left ⟶ X₀.left) (h : IsPullback q X.hom X₀.hom b),
    letI : Smooth X₀.hom := SmoothOfRelativeDimension.smooth 1 X₀.hom
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let A := (Over.pullback b).obj A₀
    let C := (Over.pullback q).obj C₀
    let p : C.left ⟶ C₀.left := Limits.pullback.fst C₀.hom q
    let rs := p ⁻¹ᵁ rs₀
    let a := evaluation X (changeRepresentation h e₀)
    let π := (Over.pullback q).map π₀
    let σ := Lie.pullAction q σ₀
    let P := (Over.pullback q).obj P₀
    let Z := Z₀.pullback q
    let a₀ := evaluation X₀ e₀
    let Δ₀ := cameralDelta X₀ rs₀ a₀ σ₀ π₀ (W.twistedAction_invariant E D) P₀ Z₀
      (deckCharacterAction α)
    ∃ (hπ : σ.IsInvariant π)
      (l : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left),
      IsPullback l (regularInclusion X rs a).left (regularInclusion X₀ rs₀ a₀).left
        (pullback.fst A₀.hom b) ∧
      ∃ (Y : Scheme.{u}) (m : Y ⟶ (regularBase X rs a).left)
        (V₁ : CameralNormalization X (regularParameter X rs a) σ π hπ m), V₁.IsUniversal ∧
      ∀ x : Over.mk (𝟙 _) ⟶ X,
        let g := (pointedNormalization X rs a π (fixedMark X x A) m).hom
        HasNormalizationStrata g ∧ (∃ r : Spec (.of k) ⟶ P.left, r ≫ P.hom = x.left) ∧
        ∀ S : RadicialStratification g, ∃ δ : S.strata.Index → ℕ,
        (∀ z : (pointedSpace X rs a π x).left,
          δ (S.strata.label z) = deltaAtPoint _ Δ₀ (l (forgetToRegular X rs a π (fixedMark X x A) z))) ∧
        ∀ r : Spec (.of k) ⟶ P.left, r ≫ P.hom = x.left →
        (∃! L, IsPointedMonodromy X rs a π x Z σ hπ r S.strata L) ∧
        ∀ L, IsPointedMonodromy X rs a π x Z σ hπ r S.strata L →
          let Z := pointedSpace X rs a π x
          let J := (CommGroupScheme.baseChange p).obj J₀
          let e := Module.finrank ℤ M
          let valid := fun (Ω : Type u) [Field Ω] (y : Z.left) =>
            let pair := L (S.strata.label y)
            ∃ (I' : Type u) (_ : Fintype I') (_ : Fintype pair.2) (b' : Module.Basis I' ℤ N),
              let T := fixedTorus Ω b' ((cameralRepresentation α).comp pair.2.subtype)
              IsFinite T.X.hom ∧ FormallyUnramified T.X.hom
          ∀ E' : RigidifiedRepresentation X J (pointedParameter X rs a π x) (fixedMark X x Z),
            (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z.left),
              let y := z (IsLocalRing.closedPoint Ω)
              let b₀ := z ≫ forgetToRegular X rs a π (fixedMark X x A) ≫ l
              let n := δ (S.strata.label y)
              n = Δ₀ Ω b₀ ∧ (valid Ω y →
                (∀ d, HasPicardAffineRank (testCurve X₀ (regularBase X₀ rs₀ a₀) (Over.mk b₀))
                  (testCentralizer X₀ J₀ (regularParameter X₀ rs₀ a₀) (Over.mk b₀)) d ↔ d = n) ∧
                ∀ d, (∃ a, HasChevalleyRanks ((CommGroupScheme.baseChange z).obj E'.group) a (e + d)) ↔
                  d = n)) ∧
            ∀ (T : Scheme.{u}) (v : T ⟶ Z.left),
              (∀ t : T, valid (AlgebraicClosure (Z.left.residueField (v t))) (v t)) →
              let G' := (CommGroupScheme.baseChange v).obj E'.group
              (∀ t : T, ∀ d : ℕ, HasAffineDimensionAt G' t d ↔ d = e + δ (S.strata.label (v t))) ∧
              ∀ n : ℕ, affineDimensionStratum G' (e + n) = {t | δ (S.strata.label (v t)) = n}

end Langlands.Ngo.Hitchin
