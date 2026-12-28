import Langlands.Ngo.Hitchin.PointedCameralFactors
import Langlands.Ngo.Hitchin.PointedStratification
import Langlands.Ngo.Hitchin.DeltaFreeDeck

/-! # The Picard kernel on the normalization strata of the pointed base -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
universe u v w
namespace Langlands.Ngo.Hitchin
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.Lie
open Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits (pullback)
open scoped Langlands.Ngo.Local
attribute [local instance] finite_weylGroup
set_option maxRecDepth 3000
set_option maxHeartbeats 5400000

/-- The cameral defect on the original base pulls back to the stratum value.
At a geometric point the same value is the dimension of the smooth stack kernel
for the marked component, with local factors on the discriminant support. -/
def PointedStratumDefectStatement : Prop :=
  ∀ (k₀ : Type u) [Field k₀] (X₀ : Over (Spec (.of k₀)))
    [SmoothOfRelativeDimension 1 X₀.hom] [IsProper X₀.hom] [GeometricallyConnected X₀.hom]
    {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {R : RootDatum I M N} [R.IsReduced] (β : R.Base), GoodCharacteristic k₀ β →
  ∀ {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X₀.left Θ} {α : Θ →* R.Aut}
    (U : ToralTwist X₀.hom τ α) {δ₀ : ToralDilation k₀ R} (E : U.Dilation δ₀) (W : U.Weyl)
    (P₀ : Over X₀.left) [IsFinite P₀.hom] [Etale P₀.hom] [Surjective P₀.hom] (s : τ.F.obj (op P₀))
    (hs : ∀ V : Over X₀.left, Function.Bijective fun f : V ⟶ P₀ => τ.F.map f.op s)
    {Jc : CommGroupScheme U.base.bundle.left} {σc : Dilation ((Over.map U.base.bundle.hom).obj Jc.X)}
    (hc : GroupDilation Jc.toGrp (.ofGm E.baseAction) σc) (D : LineBundle X₀.left)
    (ev : Cameral.Evaluation U Jc.toGrp) (he : ev.Regular), ev.IsRoot →
    letI : Smooth X₀.hom := SmoothOfRelativeDimension.smooth 1 X₀.hom
    let C₀ := E.twistedBase D
    let rs₀ := E.twistedRegular D
    let π₀ := E.twistedCover D
    let Z₀ := W.deckSections s hs
    let σ₀ := W.twistedAction E D
    let J₀ := hc.commGroup (scalarTwist σc D) (scalarTwist (.ofGm E.baseAction) D)
    ∀ [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
      {A₀ : Over (Spec (.of k₀))} [LocallyOfFiniteType A₀.hom] [QuasiCompact A₀.hom]
      (e₀ : (schemeYoneda _).obj A₀ ≅ base X₀ C₀),
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k₀))
      (X : Over (Spec (CommRingCat.of k)))
      [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom], StacksIsProjective X.hom →
    ∀ (q : X.left ⟶ X₀.left) (h : IsPullback q X.hom X₀.hom b),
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
                     Smooth N.group.X.hom ∧ topologicalKrullDim N.group.X.left = (n : WithBot ℕ∞))

end Langlands.Ngo.Hitchin
