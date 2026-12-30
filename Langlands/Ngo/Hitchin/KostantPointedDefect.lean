import Langlands.Ngo.Hitchin.PointedStratumDefect
import Langlands.Ngo.Hitchin.ComponentFrameLevel
import Langlands.Ngo.Hitchin.TwistedStabilizer
import Langlands.Ngo.Hitchin.PointedAnisotropic
import Langlands.Ngo.Hitchin.FixedTorusSections
import Langlands.Ngo.CameralTwistedComparison
import Langlands.Ngo.PinnedCentralizer

/-! # The Picard kernel and affine rank on the pointed Kostant chart -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
universe u v w
namespace Langlands.Ngo.Hitchin
open ComponentFrame
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.Lie
open Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits (pullback)
open scoped Langlands.Ngo.Local
attribute [local instance] finite_weylGroup
set_option maxRecDepth 3000
set_option maxHeartbeats 5400000

/-- The defect on the strata of the pointed Kostant chart, the stack kernel and its
local factors, and the comparison with Chevalley ranks under the fixed torus,
representability and properness hypotheses. -/
def KostantPointedDefectStatement : Prop :=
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
      (_ : ev.IsRoot) (he : ev.Regular),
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
          ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ (pointedSpace X rs a π x).left),
            let b₀ := z ≫ forgetToRegular X rs a π (fixedMark X x A) ≫ l
            let n := δ (S.strata.label (z (IsLocalRing.closedPoint Ω)))
            n = Δ₀ Ω b₀ ∧
            let pz := FramedFibre.special rs₀ a₀ b₀
            let t := b₀ ≫ (regularBase X₀ rs₀ a₀).hom
            let Xz := Over.mk (projection X₀ (Over.mk t))
            let y := (z ≫ pointedToralLift X rs a π x) ≫ pullback.fst (E.twistedSpace D).hom q
            let r₀ := ((z ≫ (pointedSpace X rs a π x).hom) ≫ r) ≫ pullback.fst P₀.hom q
            let pair := L (S.strata.label (z (IsLocalRing.closedPoint Ω)))
            Set.range (y ≫ π₀.left) ⊆ (rs₀ : Set _) ∧
            (∃ x₀ : Over.mk t ⟶ X₀, mark X₀ x₀ ≫ pz.left = y ≫ π₀.left ∧
              mark X₀ x₀ (IsLocalRing.closedPoint Ω) ∈ regularOpen X₀ rs₀ pz) ∧
            ∃ (A₁ : SplitComponent X₀ π₀ Z₀ σ₀ (W.twistedAction_invariant E D) pz y r₀ pair) (Fr : AdaptedFrames rs₀ pz D),
              let ev₁ := Fr.evaluation s E D ev hc he cameralDilation twistedTorusChart hs W
              let hev : ev₁.RespectsDeck α Z₀ σ₀ (W.twistedAction_invariant E D) :=
                Fr.evaluation_respectsDeck s E D ev hc he cameralDilation twistedTorusChart hs W
              ∃ G₁ : CommGroupScheme Xz.left, IsAffineHom G₁.X.hom ∧ Smooth G₁.X.hom ∧
              ∃ E' : UnitRestriction A₁.projection.left G₁,
              ∀ {I' : Type u} [Fintype I'] [Fintype pair.2] (b' : Module.Basis I' ℤ N),
                let C := PowerCoordinates.canonical G₁ I'
                let C' := PowerCoordinates.canonical (PowerCoordinates.power G₁ I') pair.2
                let j := A₁.fixedMap α E' C b' C' hev
                let ρ := (cameralRepresentation α).comp pair.2.subtype
                let Tfix := fixedTorus Ω b' ρ
                CameralPicardDiscs E pz j ∧
                (∃ hδ : ∃ d, HasGlobalDefect Xz j d, globalDefect Xz j hδ = n) ∧
                (letI := (Spec.preimage t).hom.toAlgebra
                 let Iz := (Over.mk t ⟶ X₀)
                 ∃ (T : Finset Iz) (ξ : Iz → (toralInvariants Ω R →ₐ[Ω] PowerSeries Ω))
                   (_ : ∀ i, Module.Finite (PowerSeries Ω) (Local.cameralAlgebra (ξ i)))
                   (d : Iz → FormalDisc X₀ t) (c : Iz → ℕ) (Q : T → GroupScheme (Spec (.of Ω))),
                   (∀ i, i ∈ T ↔ mark X₀ i (IsLocalRing.closedPoint Ω) ∉ regularOpen X₀ rs₀ pz) ∧
                   (∀ i, i ∈ T ↔ 0 < Local.discriminantOrder (ξ i)) ∧
                   (∀ i, IsSectionArc E pz i (ξ i) ∧ (d i).point = i.left ∧
                     IsCameralDisc σ₀ π₀ Z₀ ((d i).map ≫ pz.left) (ξ i) ∧
                     ξ i (rootDiscriminant Ω R) ≠ 0 ∧ IsArcConductor (ξ i) (c i) ∧
                     2 * Local.lieDefectDimension (ξ i) + c i = Local.discriminantOrder (ξ i)) ∧
                   (∀ i : T, let f := (CommGroupScheme.baseChange (d i).map).map j
                     IsCameralDiscMap (ξ i) f ∧ IsPicardDiscKernel f (Q i) ∧
                     topologicalKrullDim (Q i).X.left = (Local.lieDefectDimension (ξ i) : WithBot ℕ∞)) ∧
                   (∑ i : T, topologicalKrullDim (Q i).X.left) = (n : WithBot ℕ∞) ∧
                   topologicalKrullDim (GroupScheme.pi Q).X.left = (n : WithBot ℕ∞) ∧
                   n = ∑ i ∈ T, Local.lieDefectDimension (ξ i) ∧
                   2 * n = ∑ i ∈ T, (Local.discriminantOrder (ξ i) - c i) ∧
                   2 * (n : ℤ) = Nat.card I * Curve.degree X₀ D - ∑ i ∈ T, (c i : ℤ) ∧
                   ∃ N : PicardKernelRepresentation Xz j, Nonempty (N.group.toGrp ≅ GroupScheme.pi Q) ∧
                     Smooth N.group.X.hom ∧ topologicalKrullDim N.group.X.left = (n : WithBot ℕ∞)) ∧
                (FormallyUnramified Tfix.X.hom ↔
                  ∀ x : I' → Ω, (∀ g j, ∑ i, b'.repr (ρ g (b' i)) j • x i = x j) → x = 0) ∧
                ((letI := latticeAction (cameralRepresentation α)
                  VanishingInvariants N pair) → IsFinite Tfix.X.hom ∧
                  (IsUnit (Fintype.card pair.2 : Ω) → FormallyUnramified Tfix.X.hom)) ∧
                (IsFinite Tfix.X.hom → FormallyUnramified Tfix.X.hom →
                  RegularFrameModels X₀ rs₀ J₀ pz (Module.finrank ℤ M) ∧
                  (UnframedPicardPremise.{u} → NeutralNormPropernessPremise.{u,u,u,max w u v} →
                    RegularFrameLevel X₀ rs₀ J₀ pz (Module.finrank ℤ M) n))

end Langlands.Ngo.Hitchin
