import Langlands.Ngo.Hitchin.MarkedComponentPicardRank
import Langlands.Ngo.Hitchin.RegularFramingRank
import Langlands.Ngo.Hitchin.GroupPowers

/-! # Picard models and the affine rank at a marked cameral component -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
universe u v w
namespace Langlands.Ngo.Hitchin
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard
open Langlands.AbelianScheme
attribute [local instance] finite_weylGroup
set_option maxHeartbeats 1500000

namespace ComponentFrame

/-- The comparison at a regular mark, including the existence of both models
from the representability premise and the shift for arbitrary models. -/
def RegularFrameModels {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω]
    (X : Over (Spec (.of k))) {C : Over X.left} (rs : C.left.Opens) (J₀ : CommGroupScheme C.left)
    {t : Spec (.of Ω) ⟶ Spec (.of k)} (p : Parameter X C (Over.mk t)) (r : ℕ) : Prop :=
  let Y := Over.mk (projection X (Over.mk t))
  let J := centralizer X J₀ p
  ∀ x : Over.mk t ⟶ X, mark X x (IsLocalRing.closedPoint Ω) ∈ regularOpen X rs p →
    SmoothOfRelativeDimension r (markedGroup X J₀ p x).X.hom ∧
    (UnframedPicardPremise.{u} → Nonempty (UnframedPicardRepresentation Y J) ∧
      Nonempty (RigidifiedRepresentation X J₀ p x)) ∧
    ∀ (P : UnframedPicardRepresentation Y J) (R : RigidifiedRepresentation X J₀ p x),
      HasFramingProjection X J₀ p x P R ∧
      (∀ a d, HasChevalleyRanks P.group a d ↔ HasChevalleyRanks R.group a (r + d)) ∧
      ∀ d, HasPicardAffineRank Y J d ↔ ∃ a, HasChevalleyRanks R.group a (r + d)

/-- The rank of the unframed group and the rank of the rigidified group
at every regular mark detect the same level with the torus rank added to the framed value. -/
def RegularFrameLevel {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω]
    (X : Over (Spec (.of k))) {C : Over X.left} (rs : C.left.Opens) (J₀ : CommGroupScheme C.left)
    {t : Spec (.of Ω) ⟶ Spec (.of k)} (p : Parameter X C (Over.mk t)) (r n : ℕ) : Prop :=
  let Y := Over.mk (projection X (Over.mk t))
  let J := centralizer X J₀ p
  (∀ d, n = d ↔ HasPicardAffineRank Y J d) ∧
  ∀ x : Over.mk t ⟶ X, mark X x (IsLocalRing.closedPoint Ω) ∈ regularOpen X rs p →
    ∃ R : RigidifiedRepresentation X J₀ p x, ∀ d, n = d ↔ ∃ a, HasChevalleyRanks R.group a (r + d)

end ComponentFrame

/-- On the marked component with finite and formally unramified fixed torus,
rigidification at any regular mark shifts the affine rank by the torus rank.
The numerical comparison requires the disc and product hypotheses on the
chosen fixed map, and properness for the neutral norm presentation. -/
def ComponentFrameLevelStatement : Prop :=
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
    (e : Cameral.Evaluation B Jc.toGrp), e.Regular →
    let J₀ := h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let π := E.twistedCover D
    let rs := E.twistedRegular D
    let F := W.deckSections s hs
    let σ₀ := W.twistedAction E D
    let hπ := W.twistedAction_invariant E D
    ∀ [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
      (S : Over (Spec (.of k))) (a : Parameter X (E.twistedBase D) S),
      let U := regularBase X rs a
      let Δ := cameralDelta X rs a σ₀ π hπ P F (deckCharacterAction α)
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
        let p := FramedFibre.special rs a b
        let t := b ≫ U.hom
        let Y := Over.mk (projection X (Over.mk t))
        ∀ {y : Spec (.of Ω) ⟶ (E.twistedSpace D).left} {q : Spec (.of Ω) ⟶ P.left}
          {L : Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)) ×
            Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α))}
          (A : SplitComponent X π F σ₀ hπ p y q L)
          {I' : Type u} [Fintype I'] [Fintype L.2]
          (b' : Module.Basis I' ℤ N),
          let T := fixedTorus Ω b' ((cameralRepresentation α).comp L.2.subtype)
          Set.range (y ≫ π.left) ⊆ (rs : Set _) →
          IsFinite T.X.hom → FormallyUnramified T.X.hom →
          ComponentFrame.RegularFrameModels X rs J₀ p (Module.finrank ℤ M) ∧
          ∀ (ev : TorusEvaluation X π P J₀ M p) (hev : ev.RespectsDeck α F σ₀ hπ)
            (G : CommGroupScheme Y.left) [IsAffineHom G.X.hom] [Smooth G.X.hom]
            (E' : UnitRestriction A.projection.left G),
            let C := PowerCoordinates.canonical G I'
            let Q := PowerCoordinates.canonical (PowerCoordinates.power G I') L.2
            let j := A.fixedMap α E' C b' Q hev
            CameralPicardDiscs E p j → HasPicardDiscProduct X t j →
            HasGlobalDefect Y j (Δ Ω b) ∧
            (UnframedPicardPremise.{u} → NeutralNormPropernessPremise.{u,u,u,max w u v} →
              ComponentFrame.RegularFrameLevel X rs J₀ p (Module.finrank ℤ M) (Δ Ω b))

end Langlands.Ngo.Hitchin
