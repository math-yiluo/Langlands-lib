import Langlands.Ngo.Hitchin.FixedComponentComparison
import Langlands.Ngo.Hitchin.AdaptedLineFrames
import Langlands.Ngo.Hitchin.CameralPicardDefect
import Langlands.Ngo.Hitchin.NeutralNorm

/-! # Disc comparison and neutral norm for a marked component -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
universe u v w d
open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- The map attached to adapted frames has the completed local comparisons
on the bad locus. Smoothness and the neutral norm use the geometric inertia
bound. The conclusion about sections requires a finite unramified fixed torus. -/
def TameComponentDiscsStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {R : RootDatum I M N} [R.IsReduced] (β : R.Base), GoodCharacteristic k β →
  ∀ {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X.left Θ} {α : Θ →* R.Aut}
    (B : ToralTwist X.hom τ α) {δ : ToralDilation k R} (E : B.Dilation δ) (W : B.Weyl)
    (P : Over X.left) [IsFinite P.hom] [Etale P.hom] (s : τ.F.obj (op P))
    (hs : ∀ V : Over X.left, Function.Bijective fun f : V ⟶ P => τ.F.map f.op s)
    {Jc : CommGroupScheme B.base.bundle.left} (e : Cameral.Evaluation B Jc.toGrp)
    (he : e.Regular) {σ : Dilation ((Over.map B.base.bundle.hom).obj Jc.X)}
    (h : GroupDilation Jc.toGrp (.ofGm E.baseAction) σ) (D : LineBundle X.left),
    let J₀ := h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)
    let H₀ := cameralLineChart s e he E h cameralDilation twistedTorusChart hs W D
    let π := E.twistedCover D
    let rs := E.twistedRegular D
    let F := W.deckSections s hs
    let σ₀ := W.twistedAction E D
    let hπ := W.twistedAction_invariant E D
    ∀ [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
      (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of k))
      (a : Parameter X (E.twistedBase D) (Over.mk t)),
      e.IsRoot → (regularOpen X rs a : Set (family X (Over.mk t)).left).Nonempty →
      ∀ (Fr : AdaptedFrames rs a D),
        let v := Fr.evaluation s E D e h he cameralDilation twistedTorusChart hs W
        let hv : v.RespectsDeck α F σ₀ hπ :=
          Fr.evaluation_respectsDeck s E D e h he cameralDilation twistedTorusChart hs W
        v.Extends H₀ ∧
        ∀ (z : Spec (.of Ω) ⟶ (E.twistedSpace D).left) (r : Spec (.of Ω) ⟶ P.left)
          (L : Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)) ×
            Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)))
          (A : SplitComponent X π F σ₀ hπ a z r L),
          Set.range (z ≫ π.left) ⊆ (rs : Set _) →
          let Y := Over.mk (projection X (Over.mk t))
          let J := centralizer X J₀ a
          ComponentDeck.CurveProperties A.projection.left Y.hom ∧
          ∃ (G : CommGroupScheme Y.left), IsAffineHom G.X.hom ∧ Smooth G.X.hom ∧
          ∃ (U : UnitRestriction A.projection.left G),
          ∀ (I' : Type d) [Fintype I'] [Fintype L.2] (b : Module.Basis I' ℤ N),
            let C := PowerCoordinates.canonical G I'
            let Q := PowerCoordinates.canonical (PowerCoordinates.power G I') L.2
            let a' := A.fixedAction α U C b
            let H := Q.fixedGroup a'
            let T := fixedTorus Ω b ((cameralRepresentation α).comp L.2.subtype)
            let j := A.fixedMap α U C b Q hv
            U.IsChartMap (R := R) A.toSplit C b H₀ (j ≫ Q.fixedInclusion a') ∧
            IsIso ((CommGroupScheme.baseChange (regularOpen X rs a).ι).map j) ∧
            IsAffineHom J.X.hom ∧ Smooth J.X.hom ∧ IsAffineHom H.X.hom ∧
            Smooth H.X.hom ∧ Nonempty (Q.NeutralNorm a') ∧
            CameralPicardDiscs E a j ∧
            (IsFinite T.X.hom → FormallyUnramified T.X.hom → FiniteEtaleSections Y H)

end Langlands.Ngo.Hitchin
