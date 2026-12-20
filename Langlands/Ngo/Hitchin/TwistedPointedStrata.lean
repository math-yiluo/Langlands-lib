import Langlands.Ngo.Hitchin.PointedMaximal
import Langlands.Ngo.Hitchin.PointedTopDefect
import Langlands.Ngo.Hitchin.DeltaFreeDeck
import Langlands.Ngo.Hitchin.TwistedWeylTorsor
import Langlands.Ngo.Hitchin.WeylDeck
import Langlands.Ngo.DeckCharacterAction
import Langlands.Ngo.GoodCharacteristic

/-! # Pointed strata of the twisted Chevalley bundle -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

universe u v w z

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

/-- For a connected outer torsor and degree above twice the genus, the
pointed universal characteristic has a greatest normalization stratum
with full monodromy, Weyl inertia and zero cameral defect. -/
def TwistedPointedStrataStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (D : LineBundle X.left), 2 * (Curve.genus X : ℤ) < Curve.degree X D →
    ∀ {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
      {I : Type w} [Finite I] {N : Type z} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
      (R : RootDatum I M N) [R.IsReduced] (b : R.Base), GoodCharacteristic k b →
    ∀ {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X.left Θ} {α : Θ →* R.Aut}
      {B : ToralTwist X.hom τ α} {d : ToralDilation k R} (E : B.Dilation d) (W : B.Weyl)
      (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom] [ConnectedSpace P.left]
      (s : τ.F.obj (op P)) (hs : ∀ V : Over X.left, Function.Bijective fun t : V ⟶ P =>
        τ.F.map t.op s), HasSplitPresentation D (E.twistedBase D) →
    ∀ (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (e : (schemeYoneda _).obj A ≅ base X (E.twistedBase D)),
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      let π := E.twistedCover D
      let rs := E.twistedRegular D
      let σ := W.twistedAction E D
      let hπ := W.twistedAction_invariant E D
      let F := W.deckSections s hs
      let a := evaluation X e
      let U := regularBase X rs a
      let c := regularParameter X rs a
      let Δ := cameralDelta X rs a σ π hπ P F (deckCharacterAction α)
      let H := (SemidirectProduct.rightHom : SemidirectProduct R.weylGroup Θ (weylAction α) →* Θ).ker
      DeltaExtensionInvariant U.left Δ ∧
      (∃ (Y : Scheme.{u}) (p : Y ⟶ U.left) (V : CameralNormalization X c σ π hπ p),
        V.IsUniversal ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧
        BijectiveOnGeometricPoints p) ∧
      ∀ (x : Over.mk (𝟙 _) ⟶ X) (r : Spec (CommRingCat.of k) ⟶ P.left), r ≫ P.hom = x.left →
        let m := fixedMark X x A
        let T := pointedBase X rs a π m
        letI := pointedAction X rs a π m σ hπ
        let f := forgetToRegular X rs a π m
        let δ := fun y : T.left => deltaAtPoint U.left Δ (f y)
        IsFinite T.hom ∧ Etale T.hom ∧ Surjective T.hom ∧
        IsIso (ModObj.leftSMul (markedWeyl X rs a m W.group).X T) ∧ Etale f ∧
        Smooth (pointedSpace X rs a π x).hom ∧ GeometricallyIrreducible (pointedSpace X rs a π x).hom ∧
        ∀ (Y : Scheme.{u}) (p : Y ⟶ U.left) (V : CameralNormalization X c σ π hπ p), V.IsUniversal →
          let g := (pointedNormalization X rs a π m p).hom
          HasNormalizationStrata g ∧
          ∀ S : RadicialStratification g,
            (∀ i, ∃ n : ℕ, ∀ y, S.strata.label y = i → δ y = n) ∧
            (∃! L, IsPointedMonodromy X rs a π x F σ hπ r S.strata L) ∧
            ∀ L, IsPointedMonodromy X rs a π x F σ hπ r S.strata L →
              ∃ i, IsTop i ∧ L i = (H, ⊤) ∧ ∀ y, S.strata.label y = i → δ y = 0

end Langlands.Ngo.Hitchin
