import Langlands.Endoscopy.GeometricTransfer.KFiniteH1
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # The simply connected image on real torus cohomology -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer.KFrame
open LocalDuality AlgebraicFundamentalGroup TwistedConjugacy

local notation "L" => AlgebraicClosure ℝ
local notation "Γ" => (AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ)
local notation "B" => CommAlgCat.of ℝ (AlgebraicClosure ℝ)

variable {G : GroupScheme (Spec (CommRingCat.of ℝ))} (A : Choice ℝ G)

private theorem lift_bar {X Y : Over (Spec (CommRingCat.of ℝ))}
    (f : X ⟶ Y) [LocallyOfFiniteType f.left] [Surjective f.left] (v : barSpec ℝ ⟶ Y) :
    ∃ x : barSpec ℝ ⟶ X, x ≫ f = v := by
  obtain ⟨x, hx⟩ := Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_surjective
    (Ω := L) f.left v.left
  refine ⟨Over.homMk x ?_, Over.OverMorphism.ext hx⟩
  rw [← Over.w f, ← Category.assoc, hx, Over.w v]

local notation "π" => A.covering ≫ A.derivedInclusion

/-- A change of geometric trivialization decomposed into a cover point and a torus point. -/
theorem cover_mul_torus (g : G.affinePoints B) :
    ∃ (v : A.cover.affinePoints B) (t : affinePoints A.torus.toGrp B),
      g = A.cover.affinePointsTarget (π) B v * affinePointsTarget A.torus.toGrp A.inclusion B t := by
  have : Surjective (subgroupProductMap A.derivedInclusion A.inclusion).left :=
    derivedMaximalTorusProductSurjectivity ℝ G A.derived A.torus A.derivedInclusion A.inclusion
      A.isCover.isConnectedReductive A.isCover.isDerivedSubgroup A.isMaximal
  have : LocallyOfFiniteType (subgroupProductMap A.derivedInclusion A.inclusion).left := by
    have : Smooth A.derived.X.hom := A.isCover.isSimplyConnectedCover.isSemisimple.isConnectedReductive.smooth
    have : Smooth A.torus.toGrp.X.hom := A.isMaximal.1.smooth
    have : LocallyOfFiniteType
        ((subgroupProductMap A.derivedInclusion A.inclusion).left ≫ G.X.hom) := by
      rw [Over.w, Over.tensorObj_hom]
      infer_instance
    exact locallyOfFiniteType_of_comp _ G.X.hom
  obtain ⟨x, hx⟩ := lift_bar (subgroupProductMap A.derivedInclusion A.inclusion) g
  have h := A.isCover.isSimplyConnectedCover.isCentralIsogeny
  have := h.surjective
  have := h.locallyOfFinitePresentation
  obtain ⟨v, hv⟩ := lift_bar A.covering.hom.hom (x ≫ CartesianMonoidalCategory.fst _ _)
  refine ⟨v, x ≫ CartesianMonoidalCategory.snd _ _, ?_⟩
  change g = v ≫ (π).hom.hom * (x ≫ CartesianMonoidalCategory.snd _ _) ≫ A.inclusion.hom.hom
  rw [← hx, subgroupProductMap, MonObj.comp_mul, Grp.comp_hom_hom, ← Category.assoc v, hv,
    Category.assoc, Category.assoc]

private theorem adjust {X : Type} [Group X] [MulDistribMulAction Γ X]
    (c : Cocycle Γ X) (v : X) (σ τ : Γ) :
    v⁻¹ * c.val (σ * τ) * (σ * τ) • v =
      (v⁻¹ * c.val σ * σ • v) * σ • (v⁻¹ * c.val τ * τ • v) := by
  rw [c.property, mul_smul, smul_mul', smul_mul', smul_inv']
  group

private theorem pullback_cocycle (c : Cocycle Γ (A.cover.affinePoints B))
    (d : Γ → affinePoints A.torus.toGrp B)
    (h : ∀ σ, c.val σ ≫ (π).hom.hom = d σ ≫ A.inclusion.hom.hom) :
    ∃ e : Cocycle Γ (affinePoints A.scTorus.toGrp B),
      ∀ σ, e.val σ ≫ (CommGroupScheme.groupHom A.scToTorus).hom.hom = d σ := by
  let P := subgroupIntersection_isPullback (π) A.inclusion
  let e (σ : Γ) := P.lift (c.val σ) (d σ) (h σ)
  have he (σ : Γ) : e σ ≫ A.scInclusion.hom.hom = c.val σ := P.lift_fst _ _ _
  have : Mono A.scInclusion.hom.hom :=
    (isClosedSubgroup_subgroupIntersectionFst (π) A.isMaximal.2.1).mono_overHom
  refine ⟨⟨e, ?_⟩, fun σ => P.lift_snd _ _ _⟩
  intro σ τ
  apply (cancel_mono A.scInclusion.hom.hom).mp
  change e (σ * τ) ≫ A.scInclusion.hom.hom =
    (e σ * (galArrow σ ≫ e τ)) ≫ A.scInclusion.hom.hom
  rw [he, MonObj.mul_comp, he, Category.assoc, he]
  exact c.property σ τ

/-- The subgroup of torus classes coming from its actual inverse image in the cover. -/
def torusImage : Subgroup (TorusH1 ℝ L A.torus) := (torusH1Map ℝ L A.scToTorus).range

private theorem satisfies_pullback (c : Cocycle Γ (A.cover.affinePoints B))
    (r : Cocycle Γ (affinePoints A.torus.toGrp B))
    (g : G.affinePoints B) (hg : ∀ σ : Γ, (r.val σ ≫ A.inclusion.hom.hom) =
      g⁻¹ * (c.val σ ≫ (π).hom.hom) * σ • g) :
    ∃ (e : Cocycle Γ (affinePoints A.scTorus.toGrp B)) (t : affinePoints A.torus.toGrp B),
      ∀ σ : Γ, r.val σ = t⁻¹ * (e.val σ ≫ (CommGroupScheme.groupHom A.scToTorus).hom.hom) * σ • t := by
  obtain ⟨v, t, rfl⟩ := cover_mul_torus A g
  let c' : Cocycle Γ (A.cover.affinePoints B) :=
    ⟨fun σ => v⁻¹ * c.val σ * σ • v, adjust c v⟩
  let d (σ : Γ) := t * r.val σ * (σ • t)⁻¹
  have h (σ : Γ) : c'.val σ ≫ (π).hom.hom = d σ ≫ A.inclusion.hom.hom := by
    let P := affinePointsTarget A.cover (π) B
    let I := affinePointsTarget A.torus.toGrp A.inclusion B
    have hP : P (σ • v) = σ • P v := Category.assoc (galArrow σ) v _
    have hI : I (σ • t) = σ • I t := Category.assoc (galArrow σ) t _
    change P (v⁻¹ * c.val σ * σ • v) = I (t * r.val σ * (σ • t)⁻¹)
    have hσ : I (r.val σ) = (P v * I t)⁻¹ * P (c.val σ) * σ • (P v * I t) := hg σ
    rw [map_mul, map_mul, map_inv, hP, map_mul, map_mul, map_inv, hI, hσ, smul_mul']
    group
  obtain ⟨e, he⟩ := pullback_cocycle A c' d h
  refine ⟨e, t, fun σ => ?_⟩
  rw [he]
  dsimp only [d]
  group

/-- A torus class lifts to the cover torus exactly when its ambient image lifts to the cover. -/
theorem mem_torusImage (y : TorusH1 ℝ L A.torus) :
    y ∈ torusImage A ↔ schemeH1Map ℝ L A.inclusion y ∈ Set.range (schemeH1Map ℝ L (π)) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨schemeH1Map ℝ L A.scInclusion x, ?_⟩
    change _ = schemeH1Map ℝ L A.inclusion (schemeH1Map ℝ L (CommGroupScheme.groupHom A.scToTorus) x)
    rw [schemeH1Map_comp, schemeH1Map_comp, show A.scInclusion ≫ (π) =
      CommGroupScheme.groupHom A.scToTorus ≫ A.inclusion from subgroupIntersection_condition _ _]
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hc'⟩ := x.property
    obtain ⟨r, hr, hr'⟩ := y.property
    have he : x = lcClass c hc := Subtype.ext hc'.symm
    have hy : y = lcClass r hr := Subtype.ext hr'.symm
    rw [he, hy] at hx
    obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val hx)
    obtain ⟨e, t, ht⟩ := satisfies_pullback A c r g hg
    let f : L →ₐ[ℝ] ℂ := IsAlgClosed.lift
    let : FiniteDimensional ℝ L := FiniteDimensional.of_injective f.toLinearMap f.injective
    rw [hy]
    exact ⟨lcClass e (IsLocallyConstant.of_discrete _), Subtype.ext (Quotient.sound ⟨t, ht⟩)⟩

end Langlands.Endoscopy.GeometricTransfer.KFrame
