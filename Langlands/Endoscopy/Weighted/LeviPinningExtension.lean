import Langlands.Endoscopy.Weighted.LeviPinningSquare

/-! # Extending the pinning across the Levi cover map -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviPinningSquare
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Principal TwistedConjugacy GeometricIntegralForms GaloisPointComparison
open TorusAbelianization LeviCoverIndexProof
open scoped _root_.CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] {M G : GroupScheme (Spec (CommRingCat.of F))}
  {a : AlgebraicFundamentalGroup.Choice F M} {b : AlgebraicFundamentalGroup.Choice F G}
  {f : M ⟶ G} (R : LeviPinningSquare a b f)
  {j : b.torus.toGrp ⟶ M} (hj : j ≫ f = b.inclusion)
  (ha : a.inclusion = CommGroupScheme.groupHom R.i.hom ≫ j)

/-- The whole ambient covering torus lies in the preimage of the Levi. -/
def torusInPreimage : b.scTorus.toGrp ⟶ subgroupIntersection (b.covering ≫ b.derivedInclusion) f :=
  Limits.pullback.lift b.scInclusion (CommGroupScheme.groupHom b.scToTorus ≫ j) (by
    rw [Category.assoc,hj]
    exact subgroupIntersection_condition _ _)

theorem torusInPreimage_fst : torusInPreimage hj ≫ subgroupIntersectionFst _ _ = b.scInclusion :=
  Limits.pullback.lift_fst _ _ _

theorem torusInPreimage_snd : torusInPreimage hj ≫ subgroupIntersectionSnd _ _ =
    CommGroupScheme.groupHom b.scToTorus ≫ j := Limits.pullback.lift_snd _ _ _

include ha in
theorem torus_commutes : CommGroupScheme.groupHom R.torus ≫ torusInPreimage hj =
    a.scInclusion ≫ intoPreimage a b f := by
  apply Limits.pullback.hom_ext
  · erw [Category.assoc,Category.assoc,torusInPreimage_fst,intoPreimage_fst,R.torus_fst]
  · erw [Category.assoc,Category.assoc,torusInPreimage_snd,intoPreimage_snd,
        ← Category.assoc]
    change CommGroupScheme.groupHom (R.torus ≫ b.scToTorus) ≫ j = _
    rw [R.torus_snd]
    have e : a.scInclusion ≫ (a.covering ≫ a.derivedInclusion) =
        CommGroupScheme.groupHom a.scToTorus ≫ a.inclusion := subgroupIntersection_condition _ _
    rw [e,ha,← Category.assoc]
    rfl

variable {K : Type} [Field K] [Algebra F K]

private theorem compose {D E L : GroupScheme (Spec (CommRingCat.of F))}
    (g : D ⟶ E) (h : E ⟶ L) (x : GeometricLie.Points K D) :
    affinePointsTarget E h (CommAlgCat.of F K) (affinePointsTarget D g (CommAlgCat.of F K) x) =
    affinePointsTarget D (g ≫ h) (CommAlgCat.of F K) x := by
  change (x ≫ g.hom.hom) ≫ h.hom.hom = x ≫ g.hom.hom ≫ h.hom.hom
  rw [Category.assoc]

theorem torus_injective : Function.Injective
    (affinePointsTarget _ (torusInPreimage hj) (CommAlgCat.of F K)) := by
  intro x y he
  have h := congrArg (affinePointsTarget _ (subgroupIntersectionFst
    (b.covering ≫ b.derivedInclusion) f) (CommAlgCat.of F K)) he
  rw [compose,compose,torusInPreimage_fst] at h
  exact (ambient K b).injective h

variable {V : CommGroupScheme (Spec (CommRingCat.of F))} (θ : b.torus ≅ b.torus) (v : b.torus ⟶ V)

private theorem difference (x : Points F K b.torus) :
    push F K (𝟙 b.torus - θ.hom) x = (push F K θ.hom x)⁻¹ * x := by
  have e : push F K (𝟙 b.torus - θ.hom) x =
      push F K (𝟙 b.torus) x * (push F K θ.hom x)⁻¹ :=
    (congrArg Additive.toMul ((evalPoint x).map_sub (𝟙 b.torus) θ.hom)).trans (div_eq_mul_inv _ _)
  have hi : push F K (𝟙 b.torus) x = x := by
    change x ≫ 𝟙 _ = x
    rw [Category.comp_id]
  rw [e,hi,mul_comm]

variable {H Y : Type} [Group H] [MulAction (K ≃ₐ[F] K) Y] {B : TwistedSpace H Y}
  (ρ : GeometricLie.Points K M →* H)
  (t : PinnedTorus (points K (a.scToTorus ≫ R.i.hom ≫ (𝟙 b.torus - θ.hom) ≫ v)) B
    (ρ.comp (projection K a)))
  (hs : t.sc = (ambient K a).sc)
  (hv : ∀ x, t.ad (push F K v x) = ρ (affinePointsTarget _ j (CommAlgCat.of F K) x))
  (he : ∀ x, B.ad t.e (t.ad (push F K v x)) = t.ad (push F K v (push F K θ.hom x)))

/-- The preimage acts on the adjoint group through its second projection. -/
abbrev preimageProjection (b : AlgebraicFundamentalGroup.Choice F G) (f : M ⟶ G)
    (ρ : GeometricLie.Points K M →* H) :=
  ρ.comp (affinePointsTarget _ (subgroupIntersectionSnd (b.covering ≫ b.derivedInclusion) f)
    (CommAlgCat.of F K))

include hv he in
theorem differential (u : Points F K b.scTorus) :
    t.ad (push F K (b.scToTorus ≫ (𝟙 b.torus - θ.hom) ≫ v) u) =
    (B.ad t.e (preimageProjection b f ρ
      (affinePointsTarget _ (torusInPreimage hj) (CommAlgCat.of F K) u)))⁻¹ *
    preimageProjection b f ρ (affinePointsTarget _ (torusInPreimage hj) (CommAlgCat.of F K) u) := by
  have ep : preimageProjection b f ρ (affinePointsTarget _ (torusInPreimage hj) (CommAlgCat.of F K) u) =
      t.ad (push F K v (push F K b.scToTorus u)) := by
    rw [hv,preimageProjection,MonoidHom.comp_apply,compose,torusInPreimage_snd,← compose]
  rw [ep,he,← push_comp,← push_comp,difference,map_mul,map_inv,map_mul,map_inv]

/-- Extend the pinning from the simply connected derived cover to the preimage
in the larger cover, with the same action on adjoint torus coordinates. -/
def extension (hj : j ≫ f = b.inclusion) (ha : a.inclusion = CommGroupScheme.groupHom R.i.hom ≫ j)
    (hs : t.sc = (ambient K a).sc)
    (hv : ∀ x, t.ad (push F K v x) = ρ (affinePointsTarget _ j (CommAlgCat.of F K) x))
    (he : ∀ x, B.ad t.e (t.ad (push F K v x)) = t.ad (push F K v (push F K θ.hom x))) :
    t.CoverExtension (R.geometric K ((𝟙 b.torus - θ.hom) ≫ v)) (preimageProjection b f ρ) where
  same := R.geometric_same K _
  φ := affinePointsTarget _ (intoPreimage a b f) (CommAlgCat.of F K)
  equiv σ g := (conjugate_comp (intoPreimage a b f) σ g).symm
  projection g := by
    rw [preimageProjection,MonoidHom.comp_apply,compose,intoPreimage_snd]
    rfl
  sc := affinePointsTarget _ (torusInPreimage hj) (CommAlgCat.of F K)
  inj := torus_injective hj
  act σ u := (conjugate_comp (torusInPreimage hj) σ u).symm
  torus u := by
    rw [hs]
    change affinePointsTarget _ (torusInPreimage hj) (CommAlgCat.of F K)
        (affinePointsTarget _ (CommGroupScheme.groupHom R.torus) (CommAlgCat.of F K) u) =
      affinePointsTarget _ (intoPreimage a b f) (CommAlgCat.of F K)
        (affinePointsTarget _ a.scInclusion (CommAlgCat.of F K) u)
    rw [compose,compose,R.torus_commutes hj ha]
  diff := R.differential hj θ v ρ t hv he

end Langlands.Endoscopy.Weighted.LeviPinningSquare
