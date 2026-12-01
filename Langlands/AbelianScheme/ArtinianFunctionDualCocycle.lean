import Langlands.AbelianScheme.ArtinianDeRhamSplitDifferentials
import Langlands.AbelianScheme.ArtinianHodgeFunctionFree

/-! # Functionals on degree-one function cohomology as Čech cochain functionals -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme

open Langlands.Algebra
open Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Algebra ℚ R]
  (B : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀]
  (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)

local notation "f" => B.X.hom
local notation "k" => IsLocalRing.ResidueField R
local notation "f₀" => scalarStructure f k
local notation "U₀" => scalarAffineCover f k U

include hβ hInv in
/-- Degree-one function cycles lift from the residue field on a finite affine
cover compatible with inversion. -/
theorem functionResidueCyclesOne_surjective :
    Function.Surjective (residueCycleReduction (cechD U (functions f) 1)) := by
  apply residueCycleReduction_surjective_of_mod_boundaries (cechD U (functions f) 0)
    (cechD U (functions f) 1) (LinearMap.ext fun x => cechD_cechD U (functions f) 0 x)
  intro x
  let e := scalarFunctionCochainEquiv f k U 1
  let e₀ := scalarFunctionCochainEquiv f k U 0
  have hx : cechD U₀ (functions f₀) 1 (e x.val) = 0 := by
    rw [← scalarFunctionCochainEquiv_cechD, show (cechD U (functions f) 1).baseChange k x.val = 0
      from x.property, map_zero]
  let x₀ : structureCocycles f₀ U₀ := ⟨e x.val, hx⟩
  let q := (structureBoundaries f₀ U₀).mkQ
  obtain ⟨t, ht⟩ := (structureH1ScalarEquivOnInversionCover B U β hβ hInv k).surjective (q x₀)
  obtain ⟨c, hc⟩ := quotientTensor_unit_surjective R (structureH1 f U) (IsLocalRing.maximalIdeal R) t
  obtain ⟨z, rfl⟩ := (structureBoundaries f U).mkQ_surjective c
  change (1 : k) ⊗ₜ[R] ((structureBoundaries f U).mkQ z) = t at hc
  have ht' : scalarStructureH1Map f k U ((1 : k) ⊗ₜ[R] ((structureBoundaries f U).mkQ z)) =
      q x₀ := by
    rw [hc, ← structureH1ScalarEquivOnInversionCover_toLinearMap B U β hβ hInv k]
    exact ht
  rw [scalarStructureH1Map_tmul, one_smul, scalarPullStructureH1_class] at ht'
  have hδ : q (x₀ - scalarStructureCocycle f k U z) = 0 := by
    rw [map_sub, ht', sub_self]
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hδ
  have hb' : cechD U₀ (functions f₀) 0 b = e x.val - scalarPullFunctions f k U 1 z.val :=
    congrArg Subtype.val hb
  refine ⟨z, e₀.symm b, e.injective ?_⟩
  rw [map_add, residueCycleReduction_val, scalarFunctionCochainEquiv_tmul, one_smul,
    scalarFunctionCochainEquiv_cechD, LinearEquiv.apply_symm_apply, hb', add_sub_cancel]

include hβ hInv in
/-- The image of the degree-one function Čech differential is a direct summand. -/
theorem splitFunctionDifferentialImage :
    ∃ r : Cochains U (functions f) 2 →ₗ[R] (cechD U (functions f) 1).range,
      r.comp (cechD U (functions f) 1).range.subtype = .id := by
  have : Module.Flat R (Cochains U (functions f) 2) := functionCochain_flat B U 2
  exact splitImage_of_residueCycleReduction_surjective _
    (functionResidueCyclesOne_surjective B U β hβ hInv)

include hβ hInv in
/-- Every functional on degree-one function cohomology is induced by a
functional on degree-one function cochains vanishing on boundaries. -/
theorem exists_functionCochain_dual (φ : Module.Dual R (structureH1 f U)) :
    ∃ φ' : Module.Dual R (Cochains U (functions f) 1),
      φ'.comp (cechD U (functions f) 0) = 0 ∧
        ∀ z : structureCocycles f U, φ' z.val = φ ((structureBoundaries f U).mkQ z) := by
  obtain ⟨r, hr⟩ := splitFunctionDifferentialImage B U β hβ hInv
  let d := cechD U (functions f) 1
  have : Module.Free R (Cochains U (functions f) 2) := by
    have := functionCochain_flat B U 2
    exact free_of_flat_artinian
  have : Module.Projective R d.range := Module.Projective.of_split d.range.subtype r hr
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict d)
  have hds (y : d.range) : d (s y) = y.val := by
    have := congrArg Subtype.val (LinearMap.congr_fun hs y)
    exact this
  let p : Cochains U (functions f) 1 →ₗ[R] structureCocycles f U :=
    (LinearMap.id - s.comp d.rangeRestrict).codRestrict (structureCocycles f U) (fun x => by
      change d (x - s (d.rangeRestrict x)) = 0
      rw [map_sub, hds]
      exact sub_self _)
  have hp (z : structureCocycles f U) : p z.val = z := by
    apply Subtype.ext
    change z.val - s (d.rangeRestrict z.val) = z.val
    have hz : d.rangeRestrict z.val = 0 := Subtype.ext z.property
    rw [hz, map_zero, sub_zero]
  refine ⟨φ.comp ((structureBoundaries f U).mkQ.comp p), ?_, fun z => ?_⟩
  · apply LinearMap.ext
    intro y
    have hy : p (cechD U (functions f) 0 y) = structureBoundaryMap f U y :=
      hp (structureBoundaryMap f U y)
    change φ ((structureBoundaries f U).mkQ (p (cechD U (functions f) 0 y))) = 0
    rw [hy]
    have h0 : (structureBoundaries f U).mkQ (structureBoundaryMap f U y) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ y)
    rw [h0, map_zero]
  · change φ ((structureBoundaries f U).mkQ (p z.val)) = _
    rw [hp]

end Langlands.AbelianScheme
