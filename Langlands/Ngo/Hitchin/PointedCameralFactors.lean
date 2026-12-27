import Langlands.Ngo.Hitchin.CameralPicardSupport
import Langlands.Ngo.Hitchin.FixedComponentComparison
import Langlands.Ngo.Hitchin.AdaptedLineFrames
import Langlands.Ngo.Hitchin.PointedComponentBaseChange
import Langlands.Ngo.Hitchin.SectionRepresentation

/-! # Local Picard dimensions on the pointed chart -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
universe u v w
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits (pullback)
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.Topology Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped Langlands.Ngo.Local
namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- The sum of the dimensions of the local Picard kernels is the cameral
    defect on the pointed chart. The kernel comparison uses the component
    through the two projected coordinates of the marking. -/
def PointedCameralFactorsStatement : Prop :=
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
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
        (z : Spec (.of Ω) ⟶ (pointedSpace Y rs' a' π' x).left),
        let b := z ≫ forgetToRegular Y rs' a' π' (fixedMark Y x S') ≫ l
        let p := FramedFibre.special rs a b
        let t := b ≫ U.hom
        let Xz := Over.mk (projection X (Over.mk t))
        let y := (z ≫ pointedToralLift Y rs' a' π' x) ≫ pullback.fst (E.twistedSpace D).hom q
        let r₀ := ((z ≫ (pointedSpace Y rs' a' π' x).hom) ≫ r) ≫ pullback.fst P.hom q
        let pair := L (R'.label (z (IsLocalRing.closedPoint Ω)))
        let m := Δ Ω b
        ∃ (A : SplitComponent X π F σ₀ hπ p y r₀ pair) (Fr : AdaptedFrames rs p D),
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
              (∑ i : T, topologicalKrullDim (Q i).X.left) = (m : WithBot ℕ∞) ∧
              topologicalKrullDim (GroupScheme.pi Q).X.left = (m : WithBot ℕ∞) ∧
              m = ∑ i ∈ T, Local.lieDefectDimension (ξ i) ∧
              2 * m = ∑ i ∈ T, (Local.discriminantOrder (ξ i) - c i) ∧
              2 * (m : ℤ) = Nat.card I * Curve.degree X D - ∑ i ∈ T, (c i : ℤ) ∧
              (HasPicardDiscProduct X t j →
                ∃ N : PicardKernelRepresentation Xz j, Nonempty (N.group.toGrp ≅ GroupScheme.pi Q) ∧
                  Smooth N.group.X.hom ∧ topologicalKrullDim N.group.X.left = (m : WithBot ℕ∞))

end Langlands.Ngo.Hitchin
