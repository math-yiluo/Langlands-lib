import Langlands.Ngo.Hitchin.CameralDiscAgree
import Langlands.Ngo.Hitchin.CameralDiscFixedApply
import Langlands.Ngo.Hitchin.CameralDiscSquare
import Langlands.Ngo.Hitchin.ComponentFixedMap
import Langlands.Ngo.Hitchin.GenericDiscComparison

/-! # The integral cameral square of the global fixed map on a formal disc

Following Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8, the homomorphism
`J_a → J♭_a` restricts on each formal disc to the local comparison of the centralizer with
the normalized cameral torus. For the fixed map `SplitComponent.fixedMap` of the glued
evaluation `AdaptedFrames.evaluation`, this module proves the integral square on affine
points over a formal disc (`SplitComponent.isCameralDiscSquare_fixedMap`) and the resulting
normalized diagram on geometric generic points
(`SplitComponent.isCameralDiscMapOnGenericPoints_fixedMap`). It defines the per-point
disc input `HasGenericDiscComparisons` of the generic point criterion
`CameralPicardDiscsOfGenericStatement`. -/

noncomputable section
set_option autoImplicit false
universe u v w d z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.RelativeMultiplicativeType
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open scoped TensorProduct

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

section Square

open Langlands.GroupScheme.IntegralModel

/-- An integral cameral square whose comparison `g` satisfies the tangent comparison gives
the normalized diagram on geometric generic points. -/
theorem isCameralDiscMapOnGenericPoints_of_square {Ω : Type u} [Field Ω] {ιr : Type v}
    [Finite ιr] {M : Type u} {N : Type w} [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ιr M N} (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)
    {G H : CommGroupScheme (Spec (.of (PowerSeries Ω)))}
    [hfin : Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α)] (f : G ⟶ H)
    (g : affinePointFunctor G.toGrp ⟶
      FixedWeil.pointFunctor (Local.cameralAction α) (Local.characterAction P))
    (d : affinePointFunctor H.toGrp ≅
      FixedWeil.pointFunctor (Local.normalizedAction α) (Local.characterAction P))
    (ht : FixedWeil.TangentComparison g) (hsq : IsCameralDiscSquare α f g d) :
    IsCameralDiscMapOnGenericPoints α f := by
  refine ⟨hfin, g, d, ht, ?_⟩
  intro A x
  have h : normalizedComparison (LaurentSeries Ω) (Local.cameralAction α)
      (Local.characterAction P) g d =
      Functor.whiskerLeft (algSpec (CommRingCat.of (PowerSeries Ω))).rightOp
        (pointsMap (CommGroupScheme.groupHom f)) := by
    unfold normalizedComparison
    rw [← Category.assoc]
    change (g ≫ normalizedCoverMap α) ≫ d.inv = _
    rw [← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  rfl

end Square

section Disc

attribute [local instance] finite_weylGroup
attribute [local instance] SplitComponent.noeth

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {K : Type u} [Field K]
  {t : Spec (.of K) ⟶ Spec (.of k)}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type u} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* R.Aut} {Tw : ToralTwist X.hom ρ act}
  {dl : ToralDilation k R} (E : Tw.Dilation dl) (D : LineBundle X.left)
  {J : CommGroupScheme Tw.base.bundle.left}
  {σ : Dilation ((Over.map Tw.base.bundle.hom).obj J.X)}
  (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)
  {a : Parameter X (E.twistedBase D) (Over.mk t)} (d : FormalDisc X t)
  {P : Over X.left} (sP : ρ.F.obj (op P)) (f₀ : Over.mk d.toCurve ⟶ P)
  (s : ρ.F.obj (op (Over.mk d.toCurve))) (hsf : ρ.F.map f₀.op sP = s)
  (u : Cameral.Evaluation Tw J.toGrp)
  (Fr : AdaptedFrames (E.twistedRegular D) a D)
  (he : u.Regular) (hd : CameralDilationStatement.{u,v,w,u})
  (ht : TwistedTorusChartStatement.{u,v,w,u})
  (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op sP) (W : Tw.Weyl)
  {t₁ : Spec (.of K) ⟶ (E.twistedSpace D).left} {r₁ : Spec (.of K) ⟶ P.left}
  {Lw : Subgroup (SemidirectProduct R.weylGroup Θ (weylAction act)) ×
    Subgroup (SemidirectProduct R.weylGroup Θ (weylAction act))}
  (Sc : SplitComponent X (E.twistedCover D) (W.deckSections sP hs) (W.twistedAction E D)
    (W.twistedAction_invariant E D) a t₁ r₁ Lw)
  {ιb : Type d} [Fintype ιb] [Fintype Lw.2]
  {J₁ K₁ V₁ : CommGroupScheme (family X (Over.mk t)).left}
  (Er : UnitRestriction Sc.projection.left J₁) (U : PowerCoordinates J₁ K₁ ιb)
  (bb : Module.Basis ιb ℤ N) (Q : PowerCoordinates K₁ V₁ Lw.2)

local notation "Qd" => scalarTwist (Dilation.ofGm E.baseAction) D
local notation "Ld" => scalarTwist σ D

namespace SplitComponent

include hsf in
/-- On a formal disc inside `W i`, the base change of the fixed map of the glued
evaluation, the disc comparison of the centralizer and the identification of the
fixed torus on the disc form an integral cameral square. -/
theorem isCameralDiscSquare_fixedMap [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N] [R.IsReduced] {b : R.Base} (hg : GoodCharacteristic k b)
    [Algebra k K] (a₀ : toralInvariants k R →ₐ[k] PowerSeries K)
    [Module.Finite (PowerSeries K) (Local.cameralAlgebra (Local.extendArc a₀))]
    [IsAffineHom Sc.projection.left]
    [IsAffineHom (Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom)]
    (fN : Spec (CommRingCat.of (Local.normalizedCameral (Local.extendArc a₀))) ⟶ Sc.Z)
    (hfN : fN ≫ Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K)
        (Local.normalizedCameral (Local.extendArc a₀)))) ≫ d.map)
    (hfρ : ∀ w : R.weylGroup, fN ≫ (Sc.τ (SemidirectProduct.inl w)⁻¹).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (Local.normalizedAction (Local.extendArc a₀) w).toRingHom) ≫
        fN)
    (hc : IsInducedPresentation (Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom)
      d.map Sc.τ (discComponentMap Sc d.map) (discComponentMap_comp Sc d.map) Lw.2.subtype)
    (hn : IsInducedPresentation (Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom)
      d.map Sc.τ fN hfN SemidirectProduct.inl)
    (i : Fr.index) (hdi : Set.range d.map ⊆ Fr.W i)
    (hp : Cameral.FixedChart.param s
        (DiscChart.chart E D a d (AdaptedFrames.discLineFrame E D d Fr i hdi)) =
      Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (hr : u.IsRoot)
    (y : Over.mk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ d.toCurve) ⟶
      E.twistedSpace D)
    (hy : DeltaCodimension.DiscCover.spacePoint E (AdaptedFrames.discLineFrame E D d Fr i hdi) s
        (Over.homMk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀)) rfl) y =
      DeltaCodimension.DiscCover.splitLift k (Local.extendArc a₀))
    (hfst : fN ≫ Sc.ν ≫ splitCameralFst X P (E.twistedCover D) a ≫
        cameralLift X (E.twistedCover D) a =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫ y.left)
    (hsnd : fN ≫ Sc.ν ≫ splitCameralSnd X P (E.twistedCover D) a ≫
        pullback.fst P.hom (family X (Over.mk t)).hom =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫
        DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ f₀.left)
    (hev : (Fr.evaluation sP E D u h he hd ht hs W).RespectsDeck act (W.deckSections sP hs)
      (W.twistedAction E D) (W.twistedAction_invariant E D)) :
    IsCameralDiscSquare (Local.extendArc a₀)
      ((CommGroupScheme.baseChange d.map).map (Sc.fixedMap act Er U bb Q hev))
      (DiscChart.comparison E D h a d (AdaptedFrames.discLineFrame E D d Fr i hdi) s a₀ hg hp hr)
      (discFixedPointIso Sc d.map Er U bb Q (Local.extendArc a₀) fN hfN hfρ hc hn) := by
  apply NatTrans.ext
  funext L
  ext x : 2
  apply Subtype.ext
  apply MonoidHom.ext
  intro m
  apply Units.ext
  let x₀ := baseChangePointsEquiv d.map (centralizer X (h.commGroup Ld Qd) a).toGrp
    ((algSpec (CommRingCat.of (PowerSeries K))).obj (op L)) x
  let x' := x ≫ (CommGroupScheme.groupHom ((CommGroupScheme.baseChange d.map).map
    (Sc.fixedMap act Er U bb Q hev))).hom.hom
  have h1 : baseChangePointsEquiv d.map _ ((algSpec (CommRingCat.of (PowerSeries K))).obj (op L))
      x' = x₀ ≫ (CommGroupScheme.groupHom (Sc.fixedMap act Er U bb Q hev)).hom.hom :=
    Adjunction.homEquiv_naturality_right_symm _ _ _
  have hx : baseChangePointsEquiv d.map _ ((algSpec (CommRingCat.of (PowerSeries K))).obj (op L))
        x' ≫ (CommGroupScheme.groupHom (Q.fixedInclusion (Sc.fixedAction act Er U bb))).hom.hom =
      x₀ ≫ (CommGroupScheme.groupHom (Er.evaluationMap Sc.toSplit U
        (Fr.evaluation sP E D u h he hd ht hs W) fun j => R.toPerfPair.symm (bb.coord j))).hom.hom := by
    rw [h1, Category.assoc]
    exact congrArg (x₀ ≫ ·) (congrArg (fun φ => (CommGroupScheme.groupHom φ).hom.hom)
      (fixedMap_inclusion (A := Sc) (δ := act) (E := Er) (U := U) (b := bb) (Q := Q) hev))
  refine (discFixedPointIso_hom_app Sc d.map Er U bb Q (Local.extendArc a₀) fN hfN hfρ hc hn L x'
    (TorusEvaluation.coverPoint (Fr.evaluation sP E D u h he hd ht hs W) Sc.ν act _ _ _ Sc.τ
      Sc.comm d.map hev L x₀)
    (coverPoint_restrict Sc d.map Er U bb Q (Fr.evaluation sP E D u h he hd ht hs W) hev L x₀ x'
      hx) m).trans ?_
  exact AdaptedFrames.coverValue_disc E D h d sP f₀ s hsf u Fr a₀ Sc.ν fN hfN L he hd ht hs W hg
    i hdi hp hr y hy hfst hsnd x (Multiplicative.toAdd m)

include hsf in
/-- On a formal disc inside `W i`, the base change of the fixed map of the glued
evaluation satisfies the normalized diagram on geometric generic points, with the disc
comparison of the centralizer and the identification of the fixed torus on the disc. -/
theorem isCameralDiscMapOnGenericPoints_fixedMap [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ N] [Module.Finite ℤ N] [R.IsReduced] {b : R.Base} (hg : GoodCharacteristic k b)
    [Algebra k K] (a₀ : toralInvariants k R →ₐ[k] PowerSeries K)
    [Module.Finite (PowerSeries K) (Local.cameralAlgebra (Local.extendArc a₀))]
    [IsAffineHom Sc.projection.left]
    [IsAffineHom (Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom)]
    (fN : Spec (CommRingCat.of (Local.normalizedCameral (Local.extendArc a₀))) ⟶ Sc.Z)
    (hfN : fN ≫ Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K)
        (Local.normalizedCameral (Local.extendArc a₀)))) ≫ d.map)
    (hfρ : ∀ w : R.weylGroup, fN ≫ (Sc.τ (SemidirectProduct.inl w)⁻¹).asIso.hom.left =
      Spec.map (CommRingCat.ofHom (Local.normalizedAction (Local.extendArc a₀) w).toRingHom) ≫
        fN)
    (hc : IsInducedPresentation (Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom)
      d.map Sc.τ (discComponentMap Sc d.map) (discComponentMap_comp Sc d.map) Lw.2.subtype)
    (hn : IsInducedPresentation (Sc.ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom)
      d.map Sc.τ fN hfN SemidirectProduct.inl)
    (i : Fr.index) (hdi : Set.range d.map ⊆ Fr.W i)
    (hp : Cameral.FixedChart.param s
        (DiscChart.chart E D a d (AdaptedFrames.discLineFrame E D d Fr i hdi)) =
      Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (hr : u.IsRoot)
    (y : Over.mk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ d.toCurve) ⟶
      E.twistedSpace D)
    (hy : DeltaCodimension.DiscCover.spacePoint E (AdaptedFrames.discLineFrame E D d Fr i hdi) s
        (Over.homMk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀)) rfl) y =
      DeltaCodimension.DiscCover.splitLift k (Local.extendArc a₀))
    (hfst : fN ≫ Sc.ν ≫ splitCameralFst X P (E.twistedCover D) a ≫
        cameralLift X (E.twistedCover D) a =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫ y.left)
    (hsnd : fN ≫ Sc.ν ≫ splitCameralSnd X P (E.twistedCover D) a ≫
        pullback.fst P.hom (family X (Over.mk t)).hom =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫
        DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ f₀.left)
    (hev : (Fr.evaluation sP E D u h he hd ht hs W).RespectsDeck act (W.deckSections sP hs)
      (W.twistedAction E D) (W.twistedAction_invariant E D)) :
    IsCameralDiscMapOnGenericPoints (Local.extendArc a₀)
      ((CommGroupScheme.baseChange d.map).map (Sc.fixedMap act Er U bb Q hev)) :=
  isCameralDiscMapOnGenericPoints_of_square (Local.extendArc a₀) _
    (DiscChart.comparison E D h a d (AdaptedFrames.discLineFrame E D d Fr i hdi) s a₀ hg hp hr)
    (discFixedPointIso Sc d.map Er U bb Q (Local.extendArc a₀) fN hfN hfρ hc hn)
    (DiscChart.tangentComparison_comparison E D h a d (AdaptedFrames.discLineFrame E D d Fr i hdi)
      s a₀ hg hp hr)
    (isCameralDiscSquare_fixedMap E D h d sP f₀ s hsf u Fr he hd ht hs W Sc Er U bb Q hg a₀ fN hfN
      hfρ hc hn i hdi hp hr y hy hfst hsnd hev)

end SplitComponent

end Disc

section Curve

open DeltaCodimension
open CommRingCat (ofHom)
attribute [local instance] finite_weylGroup

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)} {ιr : Type v} [Finite ιr]
  {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ιr M N}
  {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
  {B : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
  {D : LineBundle X.left}

/-- At every point of the geometric curve outside the regular open of `a`, some formal disc
at the point and some arc carry the normalized diagram of the base change of `j` on
geometric generic points, and the arc is the disc point of the base read in the
coordinates of a line frame and a section on the same disc. -/
def HasGenericDiscComparisons (a : Parameter X (E.twistedBase D) (Over.mk t))
    {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H) : Prop :=
  letI := (Spec.preimage t).hom.toAlgebra
  let V := regularOpen X (E.twistedRegular D) a
  ∀ x : Over.mk t ⟶ X, mark X x (IsLocalRing.closedPoint Ω) ∉ V →
    ∃ (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (d : FormalDisc X t), d.point = x.left ∧
      IsCameralDiscMapOnGenericPoints α ((CommGroupScheme.baseChange d.map).map j) ∧
      ∃ (r : LineFrame D (Over.mk d.toCurve)) (s : ρ.F.obj (op (Over.mk d.toCurve))),
        DiscCover.discMap α ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
          (E.baseCoords (r.restrict (discMap d (RingHom.id Ω)))
            (ρ.F.map (discMap d (RingHom.id Ω)).op s)
            (discPoint d (RingHom.id Ω) spec_id_comp a)).left ≫ pullback.fst _ _

/-- Given the generic point criterion `CameralPicardDiscsOfGenericStatement`, generic disc
comparisons at the points outside the regular open, together with the affine and smooth
side conditions and invertibility over the nonempty regular open, give the disc
comparisons `CameralPicardDiscs`. -/
theorem cameralPicardDiscs_of_generic (hG : CameralPicardDiscsOfGenericStatement.{u,v,w,z})
    [IsAlgClosed Ω] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N] [P.IsReduced]
    (β : P.Base) (hβ : GoodCharacteristic k β) (a : Parameter X (E.twistedBase D) (Over.mk t))
    {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)
    (hV : (regularOpen X (E.twistedRegular D) a : Set (family X (Over.mk t)).left).Nonempty)
    (hJa : IsAffineHom J.toGrp.X.hom) (hHa : IsAffineHom H.toGrp.X.hom)
    (hJs : Smooth J.toGrp.X.hom) (hHs : Smooth H.toGrp.X.hom)
    (hj : IsIso ((CommGroupScheme.baseChange (regularOpen X (E.twistedRegular D) a).ι).map j))
    (hd : HasGenericDiscComparisons E a j) :
    CameralPicardDiscs E a j :=
  hG β hβ E a j hV hJa hHa hJs hHs hj hd

end Curve

end Langlands.Ngo.Hitchin
