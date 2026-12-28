import Langlands.Endoscopy.Weighted.LeviPinningExtension
import Langlands.Endoscopy.Weighted.RestrictedOrbitEmbedding

/-! # Restricting the geometric orbit embedding over a Levi -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviPinningSquare
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Principal TwistedConjugacy GeometricIntegralForms GaloisPointComparison StableOrbit
open TorusAbelianization LeviCoverIndexProof
open scoped _root_.CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {M G S : GroupScheme (Spec (CommRingCat.of F))}
  {a : AlgebraicFundamentalGroup.Choice F M} {b : AlgebraicFundamentalGroup.Choice F G}
  {f : M ⟶ G} (R : LeviPinningSquare a b f)
  {j : b.torus.toGrp ⟶ M} (hj : j ≫ f = b.inclusion)
  (ha : a.inclusion = CommGroupScheme.groupHom R.i.hom ≫ j)

local notation "J" => subgroupIntersection (b.covering ≫ b.derivedInclusion) f
local notation "s₂" => subgroupIntersectionSnd (b.covering ≫ b.derivedInclusion) f
local notation "Ω" => CommAlgCat.of F K

private theorem apply_comp {A B C : GroupScheme (Spec (CommRingCat.of F))}
    (g : A ⟶ B) (h : B ⟶ C) (x : GeometricLie.Points K A) :
    affinePointsTarget B h Ω (affinePointsTarget A g Ω x) = affinePointsTarget A (g ≫ h) Ω x := by
  change (x ≫ g.hom.hom) ≫ h.hom.hom = x ≫ g.hom.hom ≫ h.hom.hom
  rw [Category.assoc]

include ha in
theorem torus_preimage (g : GeometricLie.Points K a.cover) (u : Points F K b.scTorus)
    (e : affinePointsTarget _ (intoPreimage a b f) Ω g = affinePointsTarget _ (torusInPreimage hj) Ω u) :
    ∃ v, (ambient K a).sc v = g := by
  have h := congrArg (affinePointsTarget _ s₂ Ω) e
  rw [apply_comp,apply_comp,intoPreimage_snd,torusInPreimage_snd] at h
  have hi : CommGroupScheme.groupHom R.i.inv ≫ a.inclusion = j := by
    rw [ha,← Category.assoc]
    change CommGroupScheme.groupHom (R.i.inv ≫ R.i.hom) ≫ j = j
    rw [R.i.inv_hom_id]
    exact Category.id_comp j
  apply (ambient K a).preimage g (push F K (b.scToTorus ≫ R.i.inv) u)
  change affinePointsTarget _ (a.covering ≫ a.derivedInclusion) Ω g =
    affinePointsTarget _ a.inclusion Ω (affinePointsTarget _
      (CommGroupScheme.groupHom b.scToTorus ≫ CommGroupScheme.groupHom R.i.inv) Ω u)
  rw [apply_comp,Category.assoc,hi,h]

/-- A morphism to the preimage, restricted to the derived cover of its
source, agrees with the functorial lift through the smaller cover. -/
theorem lift_square (a : AlgebraicFundamentalGroup.Choice F M)
    (c : AlgebraicFundamentalGroup.Choice F S) (L : S ⟶ J) :
    c.coverMap a (L ≫ s₂) ≫ intoPreimage a b f = (c.covering ≫ c.derivedInclusion) ≫ L := by
  have h : (c.coverMap a (L ≫ s₂) ≫ intoPreimage a b f) ≫ s₂ =
      ((c.covering ≫ c.derivedInclusion) ≫ L) ≫ s₂ := by
    rw [Category.assoc,intoPreimage_snd,c.coverMap_comp_ambient,Category.assoc _ L]
  apply Limits.pullback.hom_ext
  · apply b.isCover.isSimplyConnectedCover.isCentralIsogeny.cancel_of_connectedReductive
      c.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    apply b.isCover.isDerivedSubgroup.isRepresentedBy.hom_ext
    have e := subgroupIntersection_condition (b.covering ≫ b.derivedInclusion) f
    have eq (x y : c.cover ⟶ J) (he : x ≫ s₂ = y ≫ s₂) :
        ((x ≫ subgroupIntersectionFst _ _) ≫ b.covering) ≫ b.derivedInclusion =
          ((y ≫ subgroupIntersectionFst _ _) ≫ b.covering) ≫ b.derivedInclusion := by
      simp only [Category.assoc,e]
      rw [← Category.assoc,he,Category.assoc]
    exact eq _ _ h
  · exact h

theorem lift_points (a : AlgebraicFundamentalGroup.Choice F M)
    (c : AlgebraicFundamentalGroup.Choice F S) (L : S ⟶ J) (g : GeometricLie.Points K c.cover) :
    affinePointsTarget _ (intoPreimage a b f) Ω
      (affinePointsTarget _ (c.coverMap a (L ≫ s₂)) Ω g) = affinePointsTarget _ L Ω (projection K c g) := by
  rw [projection,apply_comp,apply_comp,lift_square]

variable {V : CommGroupScheme (Spec (CommRingCat.of F))} (θ : b.torus ≅ b.torus) (v : b.torus ⟶ V)
  {H Y : Type} [Group H] [MulAction (K ≃ₐ[F] K) Y] {B : TwistedSpace H Y}
  (ρ : GeometricLie.Points K M →* H)
  (t : PinnedTorus (points K (a.scToTorus ≫ R.i.hom ≫ (𝟙 b.torus - θ.hom) ≫ v)) B
    (ρ.comp (projection K a)))
  (hs : t.sc = (ambient K a).sc)
  (hv : ∀ x, t.ad (push F K v x) = ρ (affinePointsTarget _ j (CommAlgCat.of F K) x))
  (he : ∀ x, B.ad t.e (t.ad (push F K v x)) = t.ad (push F K v (push F K θ.hom x)))

local notation "E" => R.extension θ v ρ t hj ha hs hv he

theorem conjugation (hc : ∀ (σ : (K ≃ₐ[F] K)) g x, σ • B.conj (ρ g) x = B.conj (ρ (σ • g)) (σ • x)) :
    (E).pinning.Conjugation where
  torus u := by
    refine ⟨push F K v (push F K b.scToTorus u),?_⟩
    change preimageProjection b f ρ (affinePointsTarget _ (torusInPreimage hj) Ω u) = t.ad _
    rw [hv,preimageProjection,MonoidHom.comp_apply,apply_comp,torusInPreimage_snd,← apply_comp]
  equivariant σ g x := by
    change σ • B.conj (ρ (affinePointsTarget _ s₂ Ω g)) x =
      B.conj (ρ (affinePointsTarget _ s₂ Ω (σ • g))) (σ • x)
    rw [hc]
    exact congrArg (fun y => B.conj (ρ y) (σ • x)) (conjugate_comp s₂ σ g)
  regular z hz := IsLocallyConstant.mul (E).pinning.regular (IsLocallyConstant.inv hz)

variable (c : AlgebraicFundamentalGroup.Choice F S)
  {X A X₀ : Type} [MulAction (K ≃ₐ[F] K) X] [MulAction (GeometricLie.Points K S) X]
  [SMulDistribClass (K ≃ₐ[F] K) (GeometricLie.Points K S) X]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) X} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]
  [MulAction (K ≃ₐ[F] K) X₀] [MulAction (GeometricLie.Points K c.cover) X₀]
  [SMulDistribClass (K ≃ₐ[F] K) (GeometricLie.Points K c.cover) X₀]
  {x₀ : MulAction.fixedPoints (K ≃ₐ[F] K) X₀} {p : LieSplitting (GeometricLie.Points K S) x A}
  {χ : LocallyConstantH1 (K ≃ₐ[F] K) A →* ℂˣ} {z : ℂˣ}

/-- Pull the actual geometric orbit embedding back along the map of covers. -/
def pullback (D : p.Restriction (GeometricLie.Points K c.cover) x₀)
    (hd : D.ι = projection K c) (i : OrbitEmbedding (p.orbit χ z) (E).pinning)
    (L : S ⟶ J) (hi : i.incl = affinePointsTarget _ L Ω) : D.Pullback E i where
  k := affinePointsTarget _ (c.coverMap a (L ≫ s₂)) Ω
  equiv σ g := (conjugate_comp (c.coverMap a (L ≫ s₂)) σ g).symm
  square g := by
    rw [hd,hi]
    exact lift_points a c L g
  preimage g u e := by rw [hs]; exact R.torus_preimage hj ha g u e
  lc _ h := h

end Langlands.Endoscopy.Weighted.LeviPinningSquare
