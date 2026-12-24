import Langlands.Endoscopy.Weighted.AmbientCharacter
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof
import Langlands.Endoscopy.Weighted.DiagramLieCoverLift
import Langlands.Endoscopy.Rigid.QuotientMapFibre
import Langlands.GroupScheme.AlgebraicFundamentalGroup
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Abelianization using the full inverse image of an ambient torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusAbelianization
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Principal GeometricLie GaloisPointComparison LeviCoverIndexProof
open scoped _root_.CategoryTheory.MonObj

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

section
variable {Γ U V G₀ Gsc Gbar : Type*} [Group Γ] [TopologicalSpace Γ]
  [CommGroup U] [CommGroup V] [Group G₀] [Group Gsc] [Group Gbar]
  [MulDistribMulAction Γ Gsc] [MulDistribMulAction Γ Gbar]
  {C : TorusComplex Γ U V} {π : Gsc →* Gbar} (L : TorusAbelianization C G₀ π)

/-- A factorization of a rational point into a geometric lift and a torus
    element already determines a total cocycle. -/
theorem rep_of_split (hp : ∀ (σ : Γ) g, π (σ • g) = σ • π g)
    (ht : ∀ σ v, L.torus (C.act₁ σ v) = σ • L.torus v)
    (hr : ∀ a, IsLocallyConstant a → C.regular a) {r : G₀}
    (hfix : ∀ σ : Γ, σ • L.rat r = L.rat r) (g : Gsc) (v : V)
    (hl : IsLocallyConstant (fun σ : Γ => σ • g)) (he : L.rat r = π g * L.torus v) :
    ∃ a : Γ → U, L.Rep r g (a, v) := by
  have h (σ : Γ) : π ((σ • g)⁻¹ * g) = L.torus (v⁻¹ * C.act₁ σ v) := by
    have hσ := hfix σ
    rw [he, smul_mul', ← hp, ← ht] at hσ
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, mul_comm (v⁻¹), map_mul, map_inv,
      ← mul_assoc, hσ, mul_inv_cancel_right]
  choose a ha using fun σ => L.preimage _ _ (h σ)
  refine ⟨a, ⟨?_, ?_, ?_⟩, he, ha⟩
  · apply hr
    exact IsLocallyConstant.desc _ L.sc (show IsLocallyConstant (fun σ => L.sc (a σ)) by
      simp only [ha]
      exact hl.comp (fun y => y⁻¹ * g)) L.injective
  · intro σ τ
    change a (σ * τ) = a σ * C.act₀ σ (a τ)
    apply L.injective
    rw [mul_comm, map_mul, L.equivariant, ha, ha, ha, mul_smul, smul_mul', smul_inv',
      mul_assoc, mul_inv_cancel_left]
  · intro σ
    apply L.faithful
    rw [L.cover, ha, h]

end

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- The two tori are the actual geometric points of the preimage and of the
    ambient maximal torus. -/
def ambientComplex : TorusComplex (K ≃ₐ[F] K) (Points K a.scTorus.toGrp) (Points K a.torus.toGrp) where
  act₀ := MulDistribMulAction.toMulAut _ _
  act₁ := MulDistribMulAction.toMulAut _ _
  d := affinePointsTarget a.scTorus.toGrp (CommGroupScheme.groupHom a.scToTorus) (CommAlgCat.of F K)
  equivariant σ u := (conjugate_comp (CommGroupScheme.groupHom a.scToTorus) σ u).symm
  regular := IsLocallyConstant

abbrev projection : Points K a.cover →* Points K G :=
  a.cover.affinePointsTarget (a.covering ≫ a.derivedInclusion) (CommAlgCat.of F K)

/-- Use the scheme-theoretic pullback to verify the full preimage property
    on geometric points. -/
def ambient : TorusAbelianization (ambientComplex K a) (rationalPoints G) (projection K a) where
  sc := affinePointsTarget a.scTorus.toGrp a.scInclusion (CommAlgCat.of F K)
  injective := by
    have : Mono a.scInclusion.hom.hom :=
      (isClosedSubgroup_subgroupIntersectionFst _ a.isMaximal.2.1).mono_overHom
    exact Rigid.QuotientMap.affinePointsTarget_injective a.scInclusion
  equivariant σ u := (conjugate_comp a.scInclusion σ u).symm
  torus := affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F K)
  faithful := by
    have : Mono a.inclusion.hom.hom := a.isMaximal.2.1.mono_overHom
    exact Rigid.QuotientMap.affinePointsTarget_injective a.inclusion
  cover u := by
    let f := a.covering ≫ a.derivedInclusion
    let p : Points K (subgroupIntersection f a.inclusion) := u
    change (p ≫ (subgroupIntersectionSnd f a.inclusion).hom.hom) ≫ a.inclusion.hom.hom =
      (p ≫ (subgroupIntersectionFst f a.inclusion).hom.hom) ≫ f.hom.hom
    rw [Category.assoc, Category.assoc, (subgroupIntersection_isPullback f a.inclusion).w]
  preimage g v h := by
    let pb := subgroupIntersection_isPullback (a.covering ≫ a.derivedInclusion) a.inclusion
    exact ⟨pb.lift g v h, pb.lift_fst g v h⟩
  rat := pointExtend F K G

theorem exists_rep [IsGalois F K] [IsAlgClosed K] (r : rationalPoints G) :
    ∃ g x, (ambient K a).Rep r g x ∧ (ambient K a).torus x.2 ∈ (center G).carrier _ := by
  have ha := a.isCover.isConnectedReductive
  have hc := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth a.cover.X.hom := hc.smooth
  have : IsAffineHom a.cover.X.hom := hc.isAffineHom
  obtain ⟨g, z, hz, h⟩ := a.isCover.exists_central_mul_lift (pointExtend F K G r)
  have hzt : z ∈ (SubgroupFunctor.range a.inclusion).carrier _ := by
    rw [← maximalTorusCentralizer F G ha a.torus a.inclusion a.isMaximal]
    exact center_le_torusCentralizer a.inclusion _ hz
  obtain ⟨v, rfl⟩ := SubgroupFunctor.mem_range.mp hzt
  obtain ⟨b, hb⟩ := (ambient K a).rep_of_split
    (fun σ s => (conjugate_comp (a.covering ≫ a.derivedInclusion) σ s).symm)
    (fun σ t => (conjugate_comp a.inclusion σ t).symm) (fun _ hx => hx)
    (r := r) (fun σ => conjugate_pointExtend G σ r) g v
    (Rigid.QuotientMap.smul_isLocallyConstant a.cover g)
    (h.trans (commute_of_mem_center hz _).eq)
  exact ⟨g, (b, v), hb, hz⟩

end Langlands.Endoscopy.Weighted.TorusAbelianization
