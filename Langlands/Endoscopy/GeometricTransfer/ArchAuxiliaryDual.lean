import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliaryFamily
import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliaryQuotient
import Langlands.Endoscopy.GeometricTransfer.ArchSupport
import Langlands.Endoscopy.GeometricTransfer.AuxiliaryChange

/-! # Auxiliary identifications on continuous stable distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Glue
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {H J K L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine L.X.left]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType L.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {κ : K ≅ K} {ψ : L ≅ L} {E : Auxiliary θ φ} {B : Auxiliary κ ψ}
  {S : StableData E} {D : StableData B}
  {W V : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints L)]
  (A : Glue S D W V)

/-- The two sets consist of semisimple points identified by the given chart. -/
structure Supports (O : Set (rationalPoints H)) (N : Set (rationalPoints K)) : Prop where
  aligned : ∃ i : ChartIso θ κ, ∀ x, A.base x = i.map x
  source : ∀ s ∈ O, TwistedSemisimple θ s
  target : ∀ s ∈ N, TwistedSemisimple κ s
  preimage : A.base ⁻¹' N = O

variable {O : Set (rationalPoints H)} {N : Set (rationalPoints K)}

theorem Supports.over {A : Glue S D W V} (h : A.Supports O N) :
    A.base ⁻¹' overSemisimple κ N = overSemisimple θ O := by
  obtain ⟨i, hi⟩ := h.aligned
  let e := rationalPoints.mapEquiv i.group
  have central (v s : rationalPoints H) :
      e v ∈ (rationalTwist κ).centralizer (A.base s) ↔
        v ∈ (rationalTwist θ).centralizer s := by
    change (rationalTwist κ).conj (rationalPoints.map i.group.hom v) (A.base s) = A.base s ↔
      (rationalTwist θ).conj v s = s
    rw [hi, ← i.map_conj, i.map_injective.eq_iff]
  have left (v s : rationalPoints H) :
      A.base ((rationalTwist θ).left v s) = (rationalTwist κ).left (e v) (A.base s) := by
    rw [hi, hi]
    change rationalPoints.map i.group.hom (v * s) * i.offset =
      rationalPoints.map i.group.hom v * (rationalPoints.map i.group.hom s * i.offset)
    rw [map_mul, mul_assoc]
  ext x
  rw [mem_preimage]
  constructor
  · rintro ⟨s, hs, _, v, hv, hu, heq⟩
    obtain ⟨a, rfl⟩ := A.base.surjective s
    obtain ⟨b, rfl⟩ := e.surjective v
    have ha : a ∈ O := h.preimage ▸ (show a ∈ A.base ⁻¹' N from hs)
    have hb : unipotentPoint b := by
      have hh := hu.map i.group.inv
      change unipotentPoint (rationalPoints.map i.group.inv
        (rationalPoints.map i.group.hom b)) at hh
      rwa [map_inv_map_hom] at hh
    exact ⟨a, ha, h.source _ ha, b, (central b a).mp hv, hb,
      A.base.injective ((left b a).trans heq)⟩
  · rintro ⟨s, hs, _, v, hv, hu, rfl⟩
    have ha : A.base s ∈ N := (show s ∈ A.base ⁻¹' N by rwa [h.preimage])
    exact ⟨_, ha, h.target _ ha, e v, (central v s).mpr hv, hu.map i.group.hom, (left v s).symm⟩

variable [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints L)]
  (k : StableConverges S W) (l : StableConverges D V)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)
  (U : ∀ q : Regular ψ, StableRepresentatives ψ q)
  (h : A.Covers) (a : A.Equivariant)

theorem quotient_symm_proj (g : (aux D V).tests) :
    (A.quotient k l T U h).symm ((stableSpace D V l U).proj g) =
      (stableSpace S W k T).proj (A.tests.symm g) := by
  apply (A.quotient k l T U h).injective
  rw [LinearEquiv.apply_symm_apply, A.quotient_proj, LinearEquiv.apply_symm_apply]

/-- The stable quotient identification is bicontinuous. -/
def stableEquiv : SI S W k T ≃L[ℂ] SI D V l U where
  __ := A.quotient k l T U h
  continuous_toFun := by
    apply ((stableSpace S W k T).continuous_iff _).mpr
    exact (stableSpace D V l U).proj.continuous.comp (A.continuous_tests a)
  continuous_invFun := by
    apply ((stableSpace D V l U).continuous_iff _).mpr
    have he : (A.quotient k l T U h).invFun ∘ (stableSpace D V l U).proj =
        (stableSpace S W k T).proj ∘ A.tests.symm := funext (A.quotient_symm_proj k l T U h)
    rw [he]
    exact (stableSpace S W k T).proj.continuous.comp (A.symm.continuous_tests a.symm)

theorem away_iff (Z : Set (rationalPoints K)) (f : (aux S W).tests) :
    A.tests f ∈ (stableSpace D V l U).away (B.project ⁻¹' Z) ↔
      f ∈ (stableSpace S W k T).away (E.project ⁻¹' (A.base ⁻¹' Z)) := by
  change Disjoint (tsupport (A.tests f).val) (B.project ⁻¹' Z) ↔
    Disjoint (tsupport f.val) (E.project ⁻¹' (A.base ⁻¹' Z))
  rw [← disjoint_image_left, A.support, disjoint_image_left, disjoint_image_left]

theorem supported_iff (Z : Set (rationalPoints K)) (δ : SI D V l U →L[ℂ] ℂ) :
    δ.comp (A.stableEquiv k l T U h a).toContinuousLinearMap ∈
        (stableSpace S W k T).supported (E.project ⁻¹' (A.base ⁻¹' Z)) ↔
      δ ∈ (stableSpace D V l U).supported (B.project ⁻¹' Z) := by
  constructor
  · intro hd g hg
    obtain ⟨f, rfl⟩ := A.tests.surjective g
    exact hd f ((A.away_iff k l T U Z f).mp hg)
  · intro hd f hf
    exact hd (A.tests f) ((A.away_iff k l T U Z f).mpr hf)

theorem stableOver_iff (hs : A.Supports O N) (δ : SI D V l U →L[ℂ] ℂ) :
    δ.comp (A.stableEquiv k l T U h a).toContinuousLinearMap ∈ stableOver S W k T O ↔
      δ ∈ stableOver D V l U N := by
  unfold stableOver
  rw [← hs.over, A.supported_iff]

/-- Pullback of stable distributions with the prescribed semisimple support. -/
def dual (hs : A.Supports O N) : stableOver D V l U N ≃ₗ[ℂ] stableOver S W k T O where
  toFun δ := ⟨δ.val.comp (A.stableEquiv k l T U h a).toContinuousLinearMap,
    (A.stableOver_iff k l T U h a hs δ.val).mpr δ.property⟩
  invFun δ := ⟨δ.val.comp (A.stableEquiv k l T U h a).symm.toContinuousLinearMap, by
    apply (A.stableOver_iff k l T U h a hs _).mp
    have he : (δ.val.comp (A.stableEquiv k l T U h a).symm.toContinuousLinearMap).comp
        (A.stableEquiv k l T U h a).toContinuousLinearMap = δ.val :=
      ContinuousLinearMap.ext fun x =>
        congrArg δ.val ((A.stableEquiv k l T U h a).symm_apply_apply x)
    rw [he]
    exact δ.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv δ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg δ.val ((A.stableEquiv k l T U h a).apply_symm_apply x)
  right_inv δ := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg δ.val ((A.stableEquiv k l T U h a).symm_apply_apply x)

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Glue
