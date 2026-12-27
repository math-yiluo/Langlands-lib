import Langlands.Ngo.Hitchin.MarkedComponentPicardRank
import Langlands.Ngo.Hitchin.PointedPicardAffineRank
import Langlands.Ngo.Hitchin.PicardDiscProduct
import Langlands.Ngo.Hitchin.PointedComponentBaseChange
import Langlands.Ngo.Hitchin.SectionRepresentation
import Langlands.Ngo.Hitchin.CoinvariantFiniteness

/-! # Affine rank on the pointed anisotropic chart of the twisted family -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
universe u v w d
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits (pullback)
open CommRingCat (ofHom)
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open scoped Langlands.Ngo.Local
open Langlands.Topology Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- Compute both ranks and both conductor sums on the actual base-changed
pointed chart. The component is recovered from the monodromy label. -/
def PointedCameralRankStatement : Prop :=
  PicardDiscProductStatement.{u} →
  UnframedPicardPremise.{u} → NeutralNormPropernessPremise.{u,d,u,max w u v} →
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {R : RootDatum I M N} [R.IsReduced] (β : R.Base), GoodCharacteristic k β →
  ∀ {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X.left Θ} {α : Θ →* R.Aut}
    (B : ToralTwist X.hom τ α) {δ : ToralDilation k R} (E : B.Dilation δ) (W : B.Weyl)
    (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom] (s : τ.F.obj (op P))
    (hs : ∀ V : Over X.left, Function.Bijective fun f : V ⟶ P => τ.F.map f.op s)
    {Jc : CommGroupScheme B.base.bundle.left} {σ : Dilation ((Over.map B.base.bundle.hom).obj Jc.X)}
    (h : GroupDilation Jc.toGrp (.ofGm E.baseAction) σ) (D : LineBundle X.left)
    (e : Cameral.Evaluation B Jc.toGrp), e.Regular → e.IsRoot →
    let J₀ := h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let π := E.twistedCover D
    let rs := E.twistedRegular D
    let F := W.deckSections s hs
    let σ₀ := W.twistedAction E D
    let hπ := W.twistedAction_invariant E D
    ∀ [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
      {S : Over (Spec (.of k))} (e₀ : (schemeYoneda _).obj S ≅ base X (E.twistedBase D))
      {B' : Scheme.{u}} {Y : Over B'} [Smooth Y.hom] {f : B' ⟶ Spec (.of k)}
      {q : Y.left ⟶ X.left} (hY : IsPullback q Y.hom X.hom f),
      let a : Parameter X (E.twistedBase D) S := evaluation X e₀
      let U : Over (Spec (.of k)) := regularBase X rs a
      let Δ := cameralDelta X rs a σ₀ π hπ P F (deckCharacterAction α)
      let S' := (Over.pullback f).obj S
      let a' : Parameter Y ((Over.pullback q).obj (E.twistedBase D)) S' :=
        evaluation Y (changeRepresentation hY e₀)
      let rs' : ((Over.pullback q).obj (E.twistedBase D)).left.Opens :=
        (pullback.fst (E.twistedBase D).hom q) ⁻¹ᵁ rs
      let π' := (Over.pullback q).map π
      let σ' := Lie.pullAction q σ₀
      ∀ (l : (regularBase Y rs' a').left ⟶ U.left),
        l ≫ (regularInclusion X rs a).left =
          (regularInclusion Y rs' a').left ≫ pullback.fst S.hom f →
      ∀ (x : Over.mk (𝟙 B') ⟶ Y) {hπ' : σ'.IsInvariant π'}
        {r : B' ⟶ ((Over.pullback q).obj P).left}
        {R' : FrontierStratification (pointedSpace Y rs' a' π' x).left}
        {L : R'.Index → Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)) ×
          Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α))},
        IsPointedMonodromy Y rs' a' π' x (F.pullback q) σ' hπ' r R' L →
      ∀ (V : U.left.Opens), IsAnisotropicOpen X J₀ (regularParameter X rs a) V →
        let Q := pointedAnisotropicOpen Y rs' a' π' (fixedMark Y x S') (l ⁻¹ᵁ V)
        let g := Q.ι ≫ forgetToRegular Y rs' a' π' (fixedMark Y x S') ≫ l
        letI := latticeAction (cameralRepresentation α)
        RestrictsToIndices R' {i | VanishingInvariants N (L i)} Q →
        DeltaExtensionInvariant U.left Δ →
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Q.toScheme),
        let p := FramedFibre.special rs a (z ≫ g)
        let t := (z ≫ g) ≫ U.hom
        let Xz := testCurve X U (Over.mk (z ≫ g))
        let Jz := testCentralizer X J₀ (regularParameter X rs a) (Over.mk (z ≫ g))
        let pair := L (R'.label (Q.ι (z (IsLocalRing.closedPoint Ω))))
        let m := Δ Ω (z ≫ g)
        Anisotropic Xz Jz ∧
        ∀ {I' : Type d} [Fintype I'] [Fintype pair.2] (b : Module.Basis I' ℤ N),
          let T := fixedTorus Ω b ((cameralRepresentation α).comp pair.2.subtype)
          (IsUnit (Fintype.card pair.2 : Ω) → IsFinite T.X.hom ∧ FormallyUnramified T.X.hom) ∧
          (IsFinite T.X.hom → FormallyUnramified T.X.hom →
            (∃ (H : CommGroupScheme Xz.left) (j : Jz ⟶ H),
              CameralPicardDiscs E p j ∧ HasGlobalDefect Xz j m) ∧
            HasPicardAffineRank Xz Jz m ∧
            (∀ n : ℕ, z (IsLocalRing.closedPoint Ω) ∈
              pointedAnisotropicDeltaStratum g (deltaAtPoint _ Δ) n ↔ HasPicardAffineRank Xz Jz n) ∧
            (∀ y : Over.mk t ⟶ X, mark X y (IsLocalRing.closedPoint Ω) ∈ regularOpen X rs p →
              SmoothOfRelativeDimension (Module.finrank ℤ M) (markedGroup X J₀ p y).X.hom ∧
              ∀ (R'' : RigidifiedRepresentation X J₀ p y) (n : ℕ),
                z (IsLocalRing.closedPoint Ω) ∈ pointedAnisotropicDeltaStratum g (deltaAtPoint _ Δ) n ↔
                  ∃ c, HasChevalleyRanks R''.group c (Module.finrank ℤ M + n)) ∧
            ∃ (D₀ : Finset (Over.mk t ⟶ X))
              (ξ : (Over.mk t ⟶ X) → (toralInvariants Ω R →ₐ[Ω] PowerSeries Ω))
              (_ : ∀ x, Module.Finite (PowerSeries Ω) (Local.cameralAlgebra (ξ x)))
              (c : (Over.mk t ⟶ X) → ℕ),
              (∀ x, x ∈ D₀ ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ regularOpen X rs p) ∧
              (∀ x, IsSectionArc E p x (ξ x) ∧ ξ x (rootDiscriminant Ω R) ≠ 0 ∧
                IsArcConductor (ξ x) (c x) ∧
                2 * Local.lieDefectDimension (ξ x) + c x = Local.discriminantOrder (ξ x)) ∧
              (∀ x, x ∈ D₀ ↔ 0 < Local.discriminantOrder (ξ x)) ∧
              m = ∑ x ∈ D₀, Local.lieDefectDimension (ξ x) ∧
              2 * m = ∑ x ∈ D₀, (Local.discriminantOrder (ξ x) - c x) ∧
              2 * (m : ℤ) = Nat.card I * Curve.degree X D - ∑ x ∈ D₀, (c x : ℤ))

end Langlands.Ngo.Hitchin
