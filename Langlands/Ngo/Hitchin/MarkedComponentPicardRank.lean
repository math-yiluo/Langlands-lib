import Langlands.Ngo.Hitchin.NeutralNormPicard
import Langlands.Ngo.Hitchin.GeometricPicardRank
import Langlands.Ngo.Hitchin.FixedComponentComparison
import Langlands.Ngo.Hitchin.LineFrameDegree

/-! # Picard rank and conductor formula for the marked normalized component -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
universe u v w d
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- The geometric comparison for the actual fixed map of a marked component.
The two model inputs, the disc comparison and the product of local kernels
are explicit. The rank of the group of classes, its level and both conductor
formulas refer to the same geometric point. -/
def MarkedComponentPicardRankStatement : Prop :=
  UnframedPicardPremise.{u} → NeutralNormPropernessPremise.{u,d,u,max w u v} →
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {R : RootDatum I M N} [R.IsReduced] (β : R.Base), GoodCharacteristic k β →
  ∀ {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X.left Θ} {α : Θ →* R.Aut}
    (B : ToralTwist X.hom τ α) {δ : ToralDilation k R} (E : B.Dilation δ) (W : B.Weyl)
    (P : Over X.left) [IsFinite P.hom] [Etale P.hom] (s : τ.F.obj (op P))
    (hs : ∀ V : Over X.left, Function.Bijective fun f : V ⟶ P => τ.F.map f.op s)
    {Jc : CommGroupScheme B.base.bundle.left} {σ : Dilation ((Over.map B.base.bundle.hom).obj Jc.X)}
    (h : GroupDilation Jc.toGrp (.ofGm E.baseAction) σ) (D : LineBundle X.left),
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
      ∀ (Z : Scheme.{u}) (r : Z ⟶ U.left), DeltaExtensionInvariant U.left Δ →
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (z : Spec (.of Ω) ⟶ Z),
        let b := z ≫ r
        let p := FramedFibre.special rs a b
        let t := b ≫ U.hom
        let Y := Over.mk (projection X (Over.mk t))
        let J := centralizer X J₀ p
        ∀ (ev : TorusEvaluation X π P J₀ M p) (hev : ev.RespectsDeck α F σ₀ hπ)
          {y : Spec (.of Ω) ⟶ (E.twistedSpace D).left} {q : Spec (.of Ω) ⟶ P.left}
          {L : Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)) ×
            Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α))}
          (A : SplitComponent X π F σ₀ hπ p y q L)
          {I' : Type d} [Fintype I'] [Fintype L.2]
          {G K V : CommGroupScheme Y.left}
          [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom V.X.hom] [Smooth V.X.hom]
          (E' : UnitRestriction A.projection.left G) (C : PowerCoordinates G K I')
          (b' : Module.Basis I' ℤ N) (Q : PowerCoordinates K V L.2),
          let T := fixedTorus Ω b' ((cameralRepresentation α).comp L.2.subtype)
          let H := Q.fixedGroup (A.fixedAction α E' C b')
          let j := A.fixedMap α E' C b' Q hev
          ComponentDeck.CurveProperties A.projection.left Y.hom →
          Nonempty (Q.NeutralNorm (A.fixedAction α E' C b')) →
          IsFinite T.X.hom → FormallyUnramified T.X.hom →
          CameralPicardDiscs E p j → HasPicardDiscProduct X t j →
          ∃ hδ : ∃ d, HasGlobalDefect Y j d,
            let m := globalDefect Y j hδ
            m = Δ Ω b ∧ HasPicardAffineRank Y J m ∧
            (∀ n : ℕ, z (IsLocalRing.closedPoint Ω) ∈
              pointedAnisotropicDeltaStratum r (deltaAtPoint _ Δ) n ↔ HasPicardAffineRank Y J n) ∧
            (∃ (R' : UnframedPicardRepresentation Y H), ProperNeutralPicard R' ∧
              ∀ P' : UnframedPicardRepresentation Y J, FiniteEtalePicardReduction j P' R' ∧
                ∃ a₀ : ℕ, HasChevalleyRanks P'.group a₀ m ∧
                  ∀ x : Over.mk t ⟶ X, mark X x (IsLocalRing.closedPoint Ω) ∈ regularOpen X rs p →
                  ∀ E'' : RigidifiedRepresentation X J₀ p x, HasFramingProjection X J₀ p x P' E'' ∧
                    ∃ n : ℕ, SmoothOfRelativeDimension n (markedGroup X J₀ p x).X.hom ∧
                      HasChevalleyRanks E''.group a₀ (n + m)) ∧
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
              2 * (m : ℤ) = Nat.card I * Curve.degree X D - ∑ x ∈ D₀, (c x : ℤ)

end Langlands.Ngo.Hitchin
