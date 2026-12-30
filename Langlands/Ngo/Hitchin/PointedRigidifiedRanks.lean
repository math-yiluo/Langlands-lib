import Langlands.Ngo.Hitchin.MarkedComponentPicardRank
import Langlands.Ngo.Hitchin.PointedPicardAffineRank
import Langlands.Ngo.Hitchin.PicardDiscProduct
import Langlands.Ngo.Hitchin.PointedComponentBaseChange
import Langlands.Ngo.Hitchin.SectionRepresentation
import Langlands.Ngo.Hitchin.CoinvariantFiniteness
import Langlands.Ngo.Hitchin.RigidifiedFamilyRanks

/-! # Rigidified ranks on the pointed anisotropic open -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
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
open Langlands.Ngo.Support DeltaCodimension

/-- Use the rigidified presentation on the changed curve itself to measure
levels of the original cameral defect, with the framing shift. -/
def PointedRigidifiedRanksStatement : Prop :=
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
        let p := pullback.fst (E.twistedBase D).hom q
        let J := (CommGroupScheme.baseChange p).obj J₀
        let Z := pointedSpace Y rs' a' π' x
        let y' := fixedMark Y x Z
        let S₀ := Over.mk (g ≫ U.hom)
        let i : S₀ ⟶ U := Over.homMk g rfl
        let c := regularParameter X rs a
        ∃ y : S₀ ⟶ X, y.left = Q.ι ≫ y'.left ≫ q ∧
          (∀ (Ω : Type u) [Field Ω] (z : Spec (.of Ω) ⟶ Q.toScheme),
            mark X (restrictedMark i y z) (IsLocalRing.closedPoint Ω) ∈
              regularOpen X rs (FramedFibre.special rs a (z ≫ g))) ∧
          ∀ {I' : Type d} [Fintype I'] (b : Module.Basis I' ℤ N),
          (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Q.toScheme),
            let pair := L (R'.label (Q.ι (z (IsLocalRing.closedPoint Ω))))
            let ρ := (cameralRepresentation α).comp pair.2.subtype
            ∀ v : I' → Ω, (∀ h j, ∑ i, b.repr (ρ h (b i)) j • v i = v j) → v = 0) →
          let e := Module.finrank ℤ M
          ∀ RQ : RigidifiedRepresentation Y J (pointedParameter Y rs' a' π' x) y',
            let G := (CommGroupScheme.baseChange Q.ι).obj RQ.group
            (∃ R₀ : RigidifiedRepresentation X J₀ ((Over.pullback X.hom).map i ≫ c) y,
              R₀.group = G) ∧
            ∀ d : ℕ, SmoothOfRelativeDimension d G.X.hom →
            (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Q.toScheme),
              let T := Over.mk (z ≫ g)
              let a₁ := FramedFibre.special rs a (z ≫ g)
              let y₁ := restrictedMark i y z
              ∃ R₁ : RigidifiedRepresentation X J₀ a₁ y₁,
                R₁.group = (CommGroupScheme.baseChange z).obj G ∧
                ∀ P₁ : UnframedPicardRepresentation (testCurve X U T)
                  (testCentralizer X J₀ c T), HasFramingProjection X J₀ a₁ y₁ P₁ R₁) ∧
            (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Q.toScheme),
              let m := Δ Ω (z ≫ g)
              ∃ a', a' + m = d - e ∧ a' + m + e = d ∧
                ∀ b t, HasChevalleyRanks ((CommGroupScheme.baseChange z).obj G) b t ↔
                  b = a' ∧ t = e + m) ∧
            (∀ y : Q.toScheme, ∀ t, HasAffineDimensionAt G y t ↔
              t = e + deltaAtPoint _ Δ (g y)) ∧
            ∀ (T : Scheme.{u}) (q : T ⟶ Q.toScheme) (n : ℕ),
              affineDimensionStratum ((CommGroupScheme.baseChange q).obj G) (e + n) =
                pointedAnisotropicDeltaStratum (q ≫ g) (deltaAtPoint _ Δ) n

end Langlands.Ngo.Hitchin
