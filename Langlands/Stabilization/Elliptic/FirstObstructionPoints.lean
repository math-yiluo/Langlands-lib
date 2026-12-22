import Langlands.Stabilization.Elliptic.FirstObstruction

/-! # Points of the inner twisting over the geometric adeles -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Global Endoscopy Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace RegularDatum

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (r : RegularDatum F G)

local notation "K" => AlgebraicClosure F
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)

variable (F) in
/-- The spectrum map `Spec(F̄ ⊗ 𝔸) → Spec F̄` of the first tensor factor. -/
abbrev adelicStructure :
    (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F B)) ⟶
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K)) :=
  (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : K →ₐ[F] B)).op

/-- The inner twisting on points over the geometric adeles. -/
def adelicIso : OverAdeles F r.G₀ ≃* OverAdeles F G :=
  r.ψ.toFun (adelicStructure F)

theorem geometricDiagonal_apply (H : GroupScheme (Spec (CommRingCat.of F)))
    (x : Lie.AffinePoints H K) : geometricDiagonal F H x = adelicStructure F ≫ x := rfl

theorem adelicIso_geometricDiagonal (x : Lie.AffinePoints r.G₀ K) :
    r.adelicIso (geometricDiagonal F r.G₀ x) =
      geometricDiagonal F G (r.ψ.toFun (𝟙 _) x) := by
  have h := r.ψ.naturality (adelicStructure F) (𝟙 _) x
  rw [Category.comp_id] at h
  exact h

theorem geometricDiagonal_extendSection (H : GroupScheme (Spec (CommRingCat.of F)))
    (x : SectionPoints F H) :
    geometricDiagonal F H (extendSection F H K x) = extendSection F H B x := by
  change adelicStructure F ≫ CartesianMonoidalCategory.toUnit _ ≫ x =
    CartesianMonoidalCategory.toUnit _ ≫ x
  rw [← Category.assoc]
  congr 1
  exact CartesianMonoidalCategory.toUnit_unique _ _

theorem geometricDiagonal_geometricPoint :
    geometricDiagonal F G r.geometricPoint = r.adelicIso (extendSection F r.G₀ B r.γ₀) := by
  rw [geometricPoint, ← adelicIso_geometricDiagonal, geometricDiagonal_extendSection]

omit [NumberField F] in
/-- Over every test scheme over `F̄`, the centralizer of the pullback of `ψ(γ₀)` is the image
under `ψ` of the points of the maximal torus. -/
theorem commute_iff (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion)
    {Z : Over (Spec (CommRingCat.of F))}
    (a : Z ⟶ (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F K))) (y : Z ⟶ G.X) :
    y * r.ψ.toFun a (CartesianMonoidalCategory.toUnit Z ≫ r.γ₀) =
        r.ψ.toFun a (CartesianMonoidalCategory.toUnit Z ≫ r.γ₀) * y ↔
      ∃ w : Z ⟶ r.a.torus.toGrp.X, r.ψ.toFun a (w ≫ r.a.inclusion.hom.hom) = y := by
  obtain ⟨y, rfl⟩ := (r.ψ.toFun a).surjective y
  rw [← map_mul, ← map_mul, (r.ψ.toFun a).injective.eq_iff, ← mem_pointCentralizer, ← hc.2,
    SubgroupFunctor.mem_range]
  exact exists_congr fun w => (r.ψ.toFun a).injective.eq_iff.symm

/-- The centralizer of `ψ(γ₀)` in `G(F̄ ⊗ 𝔸)` is the image of `T(F̄ ⊗ 𝔸)` under `ψ`. -/
theorem commute_geometricPoint_iff
    (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion) (y : OverAdeles F G) :
    y * geometricDiagonal F G r.geometricPoint = geometricDiagonal F G r.geometricPoint * y ↔
      ∃ w : OverAdeles F r.a.torus.toGrp, r.adelicIso (w ≫ r.a.inclusion.hom.hom) = y := by
  rw [geometricDiagonal_geometricPoint]
  exact r.commute_iff hc (adelicStructure F) y

/-- The centralizer of `ψ(γ₀)` in `G(F̄)` is the image of `T(F̄)` under `ψ`. -/
theorem commute_geometricPoint_iff_closure
    (hc : (r.G₀.pointCentralizer r.γ₀).IsRepresentedBy r.a.inclusion)
    (y : Lie.AffinePoints G K) :
    y * r.geometricPoint = r.geometricPoint * y ↔
      ∃ w : Lie.AffinePoints r.a.torus.toGrp K,
        r.ψ.toFun (𝟙 _) (w ≫ r.a.inclusion.hom.hom) = y :=
  r.commute_iff hc (𝟙 _) y

theorem transport_apply (t : OverAdeles F r.a.scTorus.toGrp) :
    r.transport t = r.adelicIso ((t ≫ (subgroupIntersectionSnd
      (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion).hom.hom) ≫
        r.a.inclusion.hom.hom) := by
  unfold transport adelicIso
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Category.assoc]
  rfl

theorem mono_subgroupIntersectionSnd {S : Scheme} {P P' H : GroupScheme S} (j : P ⟶ H)
    (j' : P' ⟶ H) [Mono j.hom.hom] : Mono (subgroupIntersectionSnd j j').hom.hom := by
  constructor
  intro Z x y h
  have hpb := subgroupIntersection_isPullback j j'
  refine hpb.hom_ext ?_ h
  rw [← cancel_mono j.hom.hom, Category.assoc, Category.assoc, hpb.w, reassoc_of% h]

omit [NumberField F] in
theorem mono_inclusion : Mono r.a.inclusion.hom.hom := by
  have : IsClosedImmersion r.a.inclusion.hom.hom.left := r.a.isMaximal.2.1
  exact Over.mono_of_mono_left _

omit [NumberField F] in
theorem mono_derivedInclusion : Mono r.a.derivedInclusion.hom.hom := by
  have : IsClosedImmersion r.a.derivedInclusion.hom.hom.left :=
    r.a.isCover.isDerivedSubgroup.1
  exact Over.mono_of_mono_left _

omit [NumberField F] in
theorem mono_d (h : IsDerivedSubgroup r.d) : Mono r.d.hom.hom := by
  have : IsClosedImmersion r.d.hom.hom.left := h.1
  exact Over.mono_of_mono_left _

omit [NumberField F] in
theorem isIso_covering (h : IsSimplyConnected r.a.derived) : IsIso r.a.covering :=
  h.central_isogeny_isIso _ _ r.a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple
    r.a.isCover.isSimplyConnectedCover.isCentralIsogeny

omit [NumberField F] in
theorem mono_covering (h : IsSimplyConnected r.a.derived) : Mono r.a.covering.hom.hom := by
  have := r.isIso_covering h
  have : IsIso r.a.covering.hom.hom :=
    ⟨(inv r.a.covering).hom.hom, by rw [← Grp.comp_hom_hom, IsIso.hom_inv_id, Grp.id_hom_hom],
      by rw [← Grp.comp_hom_hom, IsIso.inv_hom_id, Grp.id_hom_hom]⟩
  infer_instance

omit [NumberField F] in
/-- The map from the simply connected torus to `G₀` is a monomorphism. -/
theorem mono_scToG₀ (h : IsSimplyConnected r.a.derived) :
    Mono ((subgroupIntersectionSnd (r.a.covering ≫ r.a.derivedInclusion)
      r.a.inclusion).hom.hom ≫ r.a.inclusion.hom.hom) := by
  have := r.mono_covering h
  have := r.mono_derivedInclusion
  have := r.mono_inclusion
  have : Mono (r.a.covering ≫ r.a.derivedInclusion).hom.hom := by
    rw [Grp.comp_hom_hom]; infer_instance
  have := mono_subgroupIntersectionSnd (r.a.covering ≫ r.a.derivedInclusion) r.a.inclusion
  infer_instance

theorem transport_injective (h : IsSimplyConnected r.a.derived) :
    Function.Injective r.transport := by
  intro x y hxy
  rw [transport_apply, transport_apply, r.adelicIso.injective.eq_iff, Category.assoc,
    Category.assoc] at hxy
  have := r.mono_scToG₀ h
  exact (cancel_mono _).1 hxy

theorem derivedImage_injective (h : IsDerivedSubgroup r.d) :
    Function.Injective r.derivedImage := by
  intro x y hxy
  have := r.mono_d h
  exact (cancel_mono r.d.hom.hom).1 hxy

end RegularDatum

end Langlands.Stabilization.Elliptic
