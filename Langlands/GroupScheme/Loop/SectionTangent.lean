import Langlands.GroupScheme.Loop.TautologicalLie
import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.GroupScheme.Lie.RelativeVectorOfPoints

/-! # Lie vectors in the stabilizer of a section over a parameter -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SectionTangent

open ActionStabilizer Langlands.GroupScheme.Lie

variable {S : Scheme.{u}} {G : GroupScheme S} {V C T U : Over S} [b : ModObj G.X V]
  (ε : C ⟶ V) (c : T ⟶ C)

/-- The base change comparison supplying the correct structure map of the test. -/
def testIso : T ≅ (Over.map C.hom).obj (Over.mk c.left) := Over.isoMk (Iso.refl _) c.w

/-- Include a section of the stabilizer at `c` in the ambient group. -/
def ambient : (Over.mk c.left ⟶ (fibreGroup b ε).X) →* (T ⟶ G.X) where
  toFun x := (testIso c).hom ≫ baseChangePointsEquiv C.hom G _
    (x ≫ (fibreInclusion b ε).hom.hom)
  map_one' := by rw [MonObj.one_comp, map_one, MonObj.comp_one]
  map_mul' x y := by rw [MonObj.mul_comp, map_mul, MonObj.comp_mul]

theorem ambient_left (x : Over.mk c.left ⟶ (fibreGroup b ε).X) :
    (ambient ε c x).left = x.left ≫ (fibreInclusion b ε).hom.hom.left ≫
      pullback.fst G.X.hom C.hom := by
  change 𝟙 _ ≫ (x.left ≫ (fibreInclusion b ε).hom.hom.left) ≫ _ = _
  rw [Category.id_comp, Category.assoc]
  rfl

theorem ambient_comp (g : U ⟶ T) {d : U ⟶ C} (hg : g ≫ c = d)
    (x : Over.mk c.left ⟶ (fibreGroup b ε).X) :
    ambient ε d ((Over.homMk g.left (congrArg Over.Hom.left hg) :
      Over.mk d.left ⟶ Over.mk c.left) ≫ x) = g ≫ ambient ε c x := by
  apply Over.OverMorphism.ext
  rw [Over.comp_left, ambient_left, ambient_left, Over.comp_left]
  exact Category.assoc g.left x.left _

theorem ambient_injective [IsSeparated V.hom] : Function.Injective (ambient (G := G) ε c) := by
  have := (isClosedSubgroup_fibreInclusion b ε).mono_overHom
  intro x y h
  apply (cancel_mono (fibreInclusion b ε).hom.hom).mp
  apply (baseChangePointsEquiv C.hom G (Over.mk c.left)).injective
  exact (cancel_epi (testIso c).hom).mp h

/-- The image consists precisely of elements fixing the section. -/
theorem exists_ambient_iff (g : T ⟶ G.X) :
    (∃ x, ambient ε c x = g) ↔ g • (c ≫ ε) = c ≫ ε := by
  let h := (baseChangePointsEquiv C.hom G (Over.mk c.left)).symm ((testIso c).inv ≫ g)
  have a : baseChangePointsEquiv C.hom G (Over.mk c.left) h = (testIso c).inv ≫ g :=
    MulEquiv.apply_symm_apply _ _
  have q : (testIso c).hom ≫ basePoint (Z := C) (Over.mk c.left) = c := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  have r : (∃ x, ambient ε c x = g) ↔
      h ∈ (SubgroupFunctor.range (fibreInclusion b ε)).carrier (Over.mk c.left) := by
    change _ ↔ ∃ x, x ≫ (fibreInclusion b ε).hom.hom = h
    apply exists_congr
    intro x
    rw [← (baseChangePointsEquiv C.hom G (Over.mk c.left)).injective.eq_iff, a,
      ← cancel_epi (testIso c).hom, Iso.hom_inv_id_assoc]
    rfl
  rw [r, mem_range_fibreInclusion_iff, a, ← cancel_epi (testIso c).hom,
    SchemeAction.naturality, Iso.hom_inv_id_assoc, ← Category.assoc, q]
  rfl

lemma zero_proj (T : Over S) : infinitesimalZero T ≫ infinitesimalProj T = 𝟙 T := by
  apply Over.OverMorphism.ext
  exact prod.lift_fst _ _

/-- Differential of the inclusion on a general scheme test. -/
def differential (j : relativeKernel (fibreGroup b ε) (Over.mk c.left)) : relativeKernel G T := by
  refine ⟨ambient ε (infinitesimalProj T ≫ c) j.val, ?_⟩
  have h : infinitesimalZero T ≫ infinitesimalProj T ≫ c = c := by
    rw [← Category.assoc, zero_proj, Category.id_comp]
  rw [← ambient_comp ε _ _ h]
  change ambient ε c (infinitesimalZero (Over.mk c.left) ≫ j.val) = 1
  rw [j.property, map_one]

theorem differential_comp (g : U ⟶ T) {d : U ⟶ C} (hg : g ≫ c = d)
    (j : relativeKernel (fibreGroup b ε) (Over.mk c.left)) :
    differential ε d (relativeKernelMap (fibreGroup b ε)
      (Over.homMk g.left (congrArg Over.Hom.left hg) : Over.mk d.left ⟶ Over.mk c.left) j) =
      relativeKernelMap G g (differential ε c j) := by
  apply Subtype.ext
  exact ambient_comp ε (infinitesimalProj T ≫ c) (infinitesimalMap g)
    (d := infinitesimalProj U ≫ d) (by rw [infinitesimalMap_proj_assoc, hg]) j.val

/-- Recover the section vector in the Lie algebra of its stabilizer. -/
theorem exists_lift [IsSeparated V.hom] (L : LieChart G V) (hL : L.SelfCentralizing) :
    ∃ j : relativeKernel (fibreGroup b ε) (Over.mk c.left),
      differential ε c j = L.points T (c ≫ ε) := by
  have h := hL (c ≫ ε)
  rw [← Category.assoc] at h
  obtain ⟨x, hx⟩ := (exists_ambient_iff ε (infinitesimalProj T ≫ c) _).mpr h
  have h₀ : infinitesimalZero T ≫ infinitesimalProj T ≫ c = c := by
    rw [← Category.assoc, zero_proj, Category.id_comp]
  have hx₀ : infinitesimalZero (Over.mk c.left) ≫ x = 1 := by
    apply ambient_injective ε c
    rw [map_one]
    exact (ambient_comp ε _ _ h₀ x).trans ((congrArg (infinitesimalZero T ≫ ·) hx).trans
      (L.points T (c ≫ ε)).property)
  exact ⟨⟨x, hx₀⟩, Subtype.ext hx⟩

end Langlands.GroupScheme.Loop.SectionTangent
