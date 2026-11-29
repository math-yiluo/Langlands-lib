import Langlands.Representation.Category.Basic
import Langlands.Representation.Jacquet.CoefficientScalarRestriction
import Langlands.Representation.Smooth.FixedVectors.Definitions
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-! # The tensor-product centre action on coefficient families -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Langlands.Renard.AlgebraicFamily

open Langlands.Jacquet.CoefficientRestriction

universe uG uV uB

variable {G : Type uG} [Group G] [TopologicalSpace G]

set_option hygiene false in
set_option quotPrecheck false in
local notation "Z" => CatCenter (SmoothRep.{0, uG, uV} ℂ G)

variable {B : Type uB} [CommRing B] [Algebra ℂ B]
  {V : Type uV} [AddCommGroup V] [Module B V] [Module ℂ V] [IsScalarTower ℂ B V]
  (ρ : Representation B G V) (hρ : IsSmooth ρ)

private abbrev complexFamily : SmoothRep.{0, uG, uV} ℂ G :=
  SmoothRep.of (complexRepresentation ρ) ((isSmooth_complexRepresentation ρ).2 hρ)

private def coefficientScalarHom (b : B) : complexFamily ρ hρ ⟶ complexFamily ρ hρ :=
  SmoothRep.ofHom (Langlands.Jacquet.coefficientIntertwiner B (complexRepresentation ρ) b)

/-- The centre acts by coefficient-linear intertwiners on the family.
Linearity over the coefficient algebra follows from naturality along its scalar maps. -/
def coefficientCenterIntertwiningMap (z : Z) : ρ.IntertwiningMap ρ where
  toLinearMap :=
    { toFun := SmoothRep.hom (z.app (complexFamily ρ hρ))
      map_add' := map_add _
      map_smul' b x :=
        congrArg (fun f => SmoothRep.hom f x) (z.naturality (coefficientScalarHom ρ hρ b)) }
  isIntertwining' g := LinearMap.ext fun x =>
    LinearMap.congr_fun ((SmoothRep.hom (z.app (complexFamily ρ hρ))).isIntertwining' g) x

variable (K : Subgroup G)

/-- Restrict the centre action to the actual fixed-vector submodule. -/
def fixedVectorsCenterAction : Z →ₐ[ℂ] Module.End B (fixedVectors ρ K) where
  toFun z := fixedVectorsMap (coefficientCenterIntertwiningMap ρ hρ z) K
  map_one' := by ext x; rfl
  map_mul' z w := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' z w := by ext x; rfl
  commutes' c := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

@[simp] theorem fixedVectorsCenterAction_apply_val (z : Z) (x : fixedVectors ρ K) :
    (fixedVectorsCenterAction ρ hρ K z x).val =
      SmoothRep.hom (z.app (complexFamily ρ hρ)) x.val := rfl

/-- Extend the centre action by the existing `B`-module structure. -/
def fixedVectorsTensorCenterAction : B ⊗[ℂ] Z →ₐ[B] Module.End B (fixedVectors ρ K) :=
  AlgHom.liftEquiv ℂ B Z _ (fixedVectorsCenterAction ρ hρ K)

/-- The module over the scalar extension of the categorical centre. -/
abbrev fixedVectorsTensorCenterModule : Module (B ⊗[ℂ] Z) (fixedVectors ρ K) :=
  Module.compHom _ (fixedVectorsTensorCenterAction ρ hρ K).toRingHom

@[simp] theorem fixedVectorsTensorCenter_tmul_smul (b : B) (z : Z) (x : fixedVectors ρ K) :
    letI := fixedVectorsTensorCenterModule ρ hρ K
    (b ⊗ₜ[ℂ] z) • x = b • fixedVectorsCenterAction ρ hρ K z x := rfl

theorem fixedVectorsTensorCenter_isScalarTower :
    letI := fixedVectorsTensorCenterModule ρ hρ K
    IsScalarTower B (B ⊗[ℂ] Z) (fixedVectors ρ K) := by
  let := fixedVectorsTensorCenterModule ρ hρ K
  constructor
  intro b a x
  change fixedVectorsTensorCenterAction ρ hρ K (b • a) x =
    b • fixedVectorsTensorCenterAction ρ hρ K a x
  rw [map_smul]
  rfl

/-- On restriction to `B`, the tensor-centre span is the `B`-span of the centre orbits. -/
theorem fixedVectorsTensorCenter_span (s : Set (fixedVectors ρ K)) :
    letI := fixedVectorsTensorCenterModule ρ hρ K
    letI := fixedVectorsTensorCenter_isScalarTower ρ hρ K
    (Submodule.span (B ⊗[ℂ] Z) s).restrictScalars B =
      Submodule.span B {y | ∃ x ∈ s, ∃ z : Z, y = fixedVectorsCenterAction ρ hρ K z x} := by
  let := fixedVectorsTensorCenterModule ρ hρ K
  let := fixedVectorsTensorCenter_isScalarTower ρ hρ K
  let E := fixedVectorsCenterAction ρ hρ K
  let S := Submodule.span B {y | ∃ x ∈ s, ∃ z : Z, y = E z x}
  have hcentre (z : Z) : S ≤ S.comap (E z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, w, rfl⟩
    exact Submodule.subset_span ⟨x, hx, z * w, (LinearMap.congr_fun (map_mul E z w) x).symm⟩
  apply le_antisymm
  · let T : Submodule (B ⊗[ℂ] Z) (fixedVectors ρ K) :=
      { carrier := S
        zero_mem' := S.zero_mem
        add_mem' := S.add_mem
        smul_mem' := by
          intro a x hx
          induction a using TensorProduct.inductionOn with
          | tmul b z =>
              change (b ⊗ₜ[ℂ] z) • x ∈ S
              rw [fixedVectorsTensorCenter_tmul_smul]
              exact S.smul_mem b (hcentre z hx)
          | add a b ha hb =>
              change (a + b) • x ∈ S
              rw [add_smul]
              exact S.add_mem ha hb }
    have hs : s ⊆ T := by
      intro x hx
      exact Submodule.subset_span ⟨x, hx, 1, by simp [E]⟩
    exact fun x hx => (Submodule.span_le.mpr hs hx : x ∈ T)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, z, rfl⟩
    change E z x ∈ Submodule.span (B ⊗[ℂ] Z) s
    have h := (Submodule.span (B ⊗[ℂ] Z) s).smul_mem
      ((1 : B) ⊗ₜ[ℂ] z) (Submodule.subset_span hx)
    simpa only [fixedVectorsTensorCenter_tmul_smul, one_smul] using h

/-- Finite generation for the tensor-centre action is the fixed-vector spanning
condition using the centre orbits of finitely many vectors. -/
theorem fixedVectorsTensorCenter_finite_iff :
    letI := fixedVectorsTensorCenterModule ρ hρ K
    Module.Finite (B ⊗[ℂ] Z) (fixedVectors ρ K) ↔
      ∃ (n : ℕ) (s : Fin n → V), (∀ j, s j ∈ fixedVectors ρ K) ∧
        fixedVectors ρ K ≤ Submodule.span B {y | ∃ (j : Fin n) (z : Z),
          y = SmoothRep.hom (z.app (complexFamily ρ hρ)) (s j)} := by
  let := fixedVectorsTensorCenterModule ρ hρ K
  let := fixedVectorsTensorCenter_isScalarTower ρ hρ K
  let subtype := (fixedVectors ρ K).subtype
  have hspan {n : ℕ} (s : Fin n → fixedVectors ρ K) :
      ((Submodule.span (B ⊗[ℂ] Z) (Set.range s)).restrictScalars B).map subtype =
        Submodule.span B {y | ∃ (j : Fin n) (z : Z),
          y = SmoothRep.hom (z.app (complexFamily ρ hρ)) (s j).val} := by
    rw [fixedVectorsTensorCenter_span, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨w, ⟨_, ⟨j, rfl⟩, z, rfl⟩, rfl⟩
      exact ⟨j, z, rfl⟩
    · rintro ⟨j, z, rfl⟩
      exact ⟨_, ⟨s j, Set.mem_range_self j, z, rfl⟩, rfl⟩
  constructor
  · intro h
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := B ⊗[ℂ] Z) (M := fixedVectors ρ K)
    refine ⟨n, fun j => (s j).val, fun j => (s j).property, ?_⟩
    rw [← hspan s, hs]
    exact fun x hx => ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩
  · rintro ⟨n, s, hs, h⟩
    let t (j : Fin n) : fixedVectors ρ K := ⟨s j, hs j⟩
    change fixedVectors ρ K ≤ Submodule.span B {y | ∃ (j : Fin n) (z : Z),
      y = SmoothRep.hom (z.app (complexFamily ρ hρ)) (t j).val} at h
    rw [← hspan t] at h
    have ht : Submodule.span (B ⊗[ℂ] Z) (Set.range t) = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨y, hy, he⟩ := h x.property
      exact (Subtype.ext he : y = x) ▸ hy
    apply Module.Finite.of_fg_top
    rw [← ht]
    exact Submodule.fg_span (Set.finite_range _)

end Langlands.Renard.AlgebraicFamily
