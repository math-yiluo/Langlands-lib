import Langlands.Ngo.Hitchin.HitchinAnisotropicStrata
import Langlands.Ngo.Hitchin.KostantPicardFormulas
import Langlands.Ngo.Hitchin.CameralDeltaLoci
import Langlands.Ngo.DeckCharacterAction
import Langlands.Ngo.PinnedKostant
import Langlands.Ngo.Hitchin.TwistedStabilizer

/-! # Pointed normalization strata of the twisted Kostant family -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.Lie
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

universe u v w e

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

/-- The represented base and the universal normalization over the original
field, the reduced defect loci after arbitrary pullback, and the anisotropic
open. On the geometric curve one stratification controls the two component
quotients, the pointed monodromy pair and the defect. -/
def KostantGeometricStrataStatement : Prop :=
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
    let H₀ := cameralLineChart s ev he E hc cameralDilation twistedTorusChart hs W D
    ∃ (A₀ : Over (Spec (CommRingCat.of k₀))) (e₀ : (schemeYoneda _).obj A₀ ≅ base X₀ C₀)
      (J₀' : CommGroupScheme C₀.left) (i₀ : J₀' ⟶ J₀),
    LocallyOfFiniteType A₀.hom ∧ QuasiCompact A₀.hom ∧
    ∃ (_ : Smooth J₀.X.hom) (_ : IsAffineHom J₀.X.hom),
    ∃ _ : Smooth J₀'.X.hom, IsRelativeIdentityComponent J₀.toGrp (CommGroupScheme.groupHom i₀) ∧
    letI : Smooth X₀.hom := SmoothOfRelativeDimension.smooth 1 X₀.hom
    let a₀ := evaluation X₀ e₀
    let c₀ := regularParameter X₀ rs₀ a₀
    let hπ₀ := W.twistedAction_invariant E D
    let Δ₀ := cameralDelta X₀ rs₀ a₀ σ₀ π₀ hπ₀ P₀ Z₀ (deckCharacterAction α)
    let R₀ := regularBase X₀ rs₀ a₀
    StacksIsProjective X₀.hom ∧
    (∃ (Y₀ : Scheme.{u}) (p₀ : Y₀ ⟶ R₀.left) (V₀ : CameralNormalization X₀ c₀ σ₀ π₀ hπ₀ p₀),
      V₀.IsUniversal ∧ IsSeparated p₀ ∧ LocallyOfFiniteType p₀ ∧ QuasiCompact p₀ ∧
      LocallyOfFiniteType (p₀ ≫ R₀.hom) ∧ QuasiCompact (p₀ ≫ R₀.hom) ∧
      BijectiveOnGeometricPoints p₀) ∧
    DeltaExtensionInvariant R₀.left Δ₀ ∧
    (∀ (T : Scheme.{u}) (f : T ⟶ R₀.left), HasDeltaLoci T (fun t => deltaAtPoint R₀.left Δ₀ (f t))) ∧
    (∃! U, IsAnisotropicOpen X₀ J₀ c₀ U) ∧
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k₀))
      [IsIntegralHom b] [Surjective b] (X : Over (Spec (CommRingCat.of k)))
      [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
      (q : X.left ⟶ X₀.left) (h : IsPullback q X.hom X₀.hom b),
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let A := (Over.pullback b).obj A₀
    let C := (Over.pullback q).obj C₀
    let p : C.left ⟶ C₀.left := Limits.pullback.fst C₀.hom q
    let rs := p ⁻¹ᵁ rs₀
    let a := evaluation X (changeRepresentation h e₀)
    let J := (CommGroupScheme.baseChange p).obj J₀
    let J' := (CommGroupScheme.baseChange p).obj J₀'
    letI : Smooth J.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd J₀.X.hom p))
    letI : Smooth J'.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd J₀'.X.hom p))
    let π := (Over.pullback q).map π₀
    let σ := Lie.pullAction q σ₀
    let P := (Over.pullback q).obj P₀
    let Z := Z₀.pullback q
    let H := H₀.pullback q
    ∀ (K : Type e) [Field K] [IsAlgClosed K] [CharZero K],
    let ρ := cameralRepresentation α
    let W₀ : (Multiplicative N →* Kˣ) → Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)) :=
      cameralReflectionSubgroup α
    let c := regularParameter X rs a
    letI := latticeAction ρ
    ∃ hπ : σ.IsInvariant π, H.RespectsDeck α Z σ hπ ∧
    ∃ (l : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left),
      IsPullback l (regularInclusion X rs a).left (regularInclusion X₀ rs₀ a₀).left
        (Limits.pullback.fst A₀.hom b) ∧ IsIntegralHom l ∧ Surjective l ∧
      (∀ y : (regularBase X rs a).left,
        deltaAtPoint _ (cameralDelta X rs a σ π hπ P Z (deckCharacterAction α)) y =
        deltaAtPoint R₀.left Δ₀ (l y)) ∧
        ∃ (Y : Scheme.{u}) (m : Y ⟶ (regularBase X rs a).left)
          (V : CameralNormalization X c σ π hπ m), V.IsUniversal ∧
          ∀ x : Over.mk (𝟙 _) ⟶ X,
            ∃ (r : Spec (CommRingCat.of k) ⟶ P.left)
              (S : RadicialStratification (pointedNormalization X rs a π (fixedMark X x A) m).hom)
              (F : S.strata.Index → Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)) ×
                Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α))),
              r ≫ P.hom = x.left ∧ IsPointedMonodromy X rs a π x Z σ hπ r S.strata F ∧
              GeometricPicardQuotients X J J' (pointedParameter X rs a π x) ρ W₀ (F ∘ S.strata.label) ∧
              NeutralStalkComparison X₀ J₀' c₀ (forgetToRegular X rs a π (fixedMark X x A) ≫ l)
                ρ (F ∘ S.strata.label) ∧
              (∃ d : S.strata.Index → ℕ, Antitone d ∧
                ∀ z, deltaAtPoint R₀.left Δ₀ ((forgetToRegular X rs a π (fixedMark X x A) ≫ l) z) =
                  d (S.strata.label z)) ∧
              ∀ U, IsAnisotropicOpen X₀ J₀ c₀ U →
                RestrictsToIndices S.strata {j | VanishingInvariants N (F j)}
                  (pointedAnisotropicOpen X rs a π (fixedMark X x A) (l ⁻¹ᵁ U))

end Langlands.Ngo.Hitchin
