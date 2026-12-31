import Langlands.Ngo.Hitchin.CameralPicardSupport
import Langlands.Ngo.Hitchin.FixedComponentComparison
import Langlands.Ngo.Hitchin.AdaptedLineFrames
import Langlands.Ngo.Hitchin.ComponentFrameLevel

/-! # Picard defect on the full generically regular base -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
universe u v w
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Topology Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped Langlands.Ngo.Local
namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- Every geometric generically regular parameter admits a component marked over the
regular open. For any such choice, compute the stack kernel and conductor, and
under the fixed subgroup condition compare the unframed and rigidified ranks. -/
def RegularCameralDefectStatement : Prop :=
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
    (e : Cameral.Evaluation B Jc.toGrp) (he : e.Regular), e.IsRoot →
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
        let Xz := Over.mk (projection X (Over.mk t))
        let m := Δ Ω b
        (∃ y r₀ pair, Set.range (y ≫ π.left) ⊆ (rs : Set _) ∧
          Nonempty (SplitComponent X π F σ₀ hπ p y r₀ pair)) ∧
        ∀ {y r₀ pair} (A : SplitComponent X π F σ₀ hπ p y r₀ pair),
          Set.range (y ≫ π.left) ⊆ (rs : Set _) →
        ∃ Fr : AdaptedFrames rs p D,
          let ev := Fr.evaluation s E D e h he cameralDilation twistedTorusChart hs W
          let hev : ev.RespectsDeck α F σ₀ hπ :=
            Fr.evaluation_respectsDeck s E D e h he cameralDilation twistedTorusChart hs W
          ∃ G : CommGroupScheme Xz.left, IsAffineHom G.X.hom ∧ Smooth G.X.hom ∧
          ∃ E' : UnitRestriction A.projection.left G,
          ∀ {I' : Type u} [Fintype I'] [Fintype pair.2] (b' : Module.Basis I' ℤ N),
            let C := PowerCoordinates.canonical G I'
            let C' := PowerCoordinates.canonical (PowerCoordinates.power G I') pair.2
            let j := A.fixedMap α E' C b' C' hev
            letI := (Spec.preimage t).hom.toAlgebra
            let Z := (Over.mk t ⟶ X)
            CameralPicardDiscs E p j ∧
            (∃ hδ : ∃ d, HasGlobalDefect Xz j d, globalDefect Xz j hδ = m) ∧
            (let T := fixedTorus Ω b' ((cameralRepresentation α).comp pair.2.subtype)
             IsFinite T.X.hom → FormallyUnramified T.X.hom →
              ComponentFrame.RegularFrameModels X rs J₀ p (Module.finrank ℤ M) ∧
              (UnframedPicardPremise.{u} → NeutralNormPropernessPremise.{u,u,u,max w u v} →
                ComponentFrame.RegularFrameLevel X rs J₀ p (Module.finrank ℤ M) m)) ∧
            ∃ (T : Finset Z) (ξ : Z → (toralInvariants Ω R →ₐ[Ω] PowerSeries Ω))
              (_ : ∀ i, Module.Finite (PowerSeries Ω) (Local.cameralAlgebra (ξ i)))
              (d : Z → FormalDisc X t) (c : Z → ℕ) (Q : T → GroupScheme (Spec (.of Ω))),
              (∀ i, i ∈ T ↔ mark X i (IsLocalRing.closedPoint Ω) ∉ regularOpen X rs p) ∧
              (∀ i, i ∈ T ↔ 0 < Local.discriminantOrder (ξ i)) ∧
              (∀ i, IsSectionArc E p i (ξ i) ∧ (d i).point = i.left ∧
                IsCameralDisc σ₀ π F ((d i).map ≫ p.left) (ξ i) ∧
                ξ i (rootDiscriminant Ω R) ≠ 0 ∧ IsArcConductor (ξ i) (c i) ∧
                2 * Local.lieDefectDimension (ξ i) + c i = Local.discriminantOrder (ξ i)) ∧
              (∀ i : T, let f := (CommGroupScheme.baseChange (d i).map).map j
                IsCameralDiscMap (ξ i) f ∧ IsPicardDiscKernel f (Q i) ∧
                topologicalKrullDim (Q i).X.left = (Local.lieDefectDimension (ξ i) : WithBot ℕ∞)) ∧
              m = ∑ i ∈ T, Local.lieDefectDimension (ξ i) ∧
              2 * m = ∑ i ∈ T, (Local.discriminantOrder (ξ i) - c i) ∧
              2 * (m : ℤ) = Nat.card I * Curve.degree X D - ∑ i ∈ T, (c i : ℤ) ∧
              ∃ N : PicardKernelRepresentation Xz j, Nonempty (N.group.toGrp ≅ GroupScheme.pi Q) ∧
                Smooth N.group.X.hom ∧ topologicalKrullDim N.group.X.left = (m : WithBot ℕ∞)

end Langlands.Ngo.Hitchin
