import Langlands.AbelianScheme.ArtinianDeRhamBaseChange
import Langlands.Algebra.ArtinianSplitDifferential
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarExterior
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Split images of the first Čech–de Rham differentials -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 768
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme

open Langlands.Algebra
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (smooth_secHom)

variable {R : Type u} [CommRing R] [IsLocalRing R]
  (B : AbelianScheme (Spec (CommRingCat.of R))) (U : Scheme.AffineOpenCover.{u} B.X.left)
  [Finite U.I₀]

local notation "f" => B.X.hom
local notation "k" => IsLocalRing.ResidueField R
local notation "f₀" => scalarStructure f k
local notation "U₀" => scalarAffineCover f k U

private abbrev residueAbelian := (baseChange (scalarBaseMap (R := R) k)).obj B

omit [IsLocalRing R] [Finite U.I₀] in
private lemma const_cechD (r : R) :
    cechD U (functions f) 0
      (fun σ => algebraMap R (tupleSections f U σ) r) = 0 := by
  let a : (functions f).obj (op ⊤) := algebraMap R (sectionRing f ⊤) r
  have h : globalCochain U (functions f) a = (fun σ => algebraMap R (tupleSections f U σ) r) := by
    funext σ
    exact ((sectionAlgebras f).map (homOfLE
      (le_top : inter (coverOpens U) σ ≤ ⊤)).op).hom.commutes r
  rw [← h]
  exact cechD_globalCochain U (functions f) a

/-- A degree-zero cycle on the residue scheme lifts to a degree-zero cycle. -/
theorem deRhamResidueCyclesZero_surjective :
    Function.Surjective (residueCycleReduction (D0 f U)) := by
  let B₀ := residueAbelian B
  let : IsIso (Scheme.Hom.appTop f) := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
    _ _ _ inferInstance inferInstance inferInstance ⊤
  let : IsIso (Scheme.Hom.appTop f₀) := Langlands.AlgebraicGeometry.smoothProperConnectedGlobalFunctions
    _ _ _ (show Smooth B₀.X.hom from inferInstance) (show IsProper B₀.X.hom from inferInstance)
    (show GeometricallyConnected B₀.X.hom from inferInstance) ⊤
  intro x
  let e := scalarFunctionCochainEquiv f k U 0
  have hx : D0 f₀ U₀ (e x.val) = 0 := by
    rw [← scalarTotalOneEquiv_D0, show (D0 f U).baseChange k x.val = 0 from x.property, map_zero]
  have hx₁ : cechD U₀ (functions f₀) 0 (e x.val) = 0 := congrArg Prod.fst hx
  obtain ⟨c, hc, _⟩ := existsUnique_scalar_of_cechD_zero U₀ f₀ _ hx₁
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (R := R) c
  let a : C0 f U := fun σ => algebraMap R (tupleSections f U σ) r
  have ha : D0 f U a = 0 := Prod.ext (const_cechD B U r)
    (cochainMap_exteriorD0_eq_zero_of_cechD_eq_zero U f a (const_cechD B U r))
  refine ⟨⟨a, ha⟩, Subtype.ext (e.injective ?_)⟩
  change scalarFunctionCochainEquiv f k U 0 ((1 : k) ⊗ₜ[R] a) = e x.val
  rw [scalarFunctionCochainEquiv_tmul, one_smul]
  funext σ
  rw [scalarPullFunctions_apply, hc σ]
  exact (scalarTupleMap_commutes f k U σ r).trans
    (congrArg (algebraMap k (tupleSections f₀ U₀ σ)) hr)

variable [IsArtinianRing R] [Algebra ℚ R]

/-- Degree-one cycles lift on a finite affine cover compatible with inversion. -/
theorem deRhamResidueCyclesOne_surjective
    (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i))
    (hInv : Function.Involutive β) :
    Function.Surjective (residueCycleReduction (D1 f U)) := by
  apply residueCycleReduction_surjective_of_mod_boundaries (D0 f U) (D1 f U) (D1_comp_D0 f U)
  intro x
  let e := scalarTotalOneEquiv f k U
  let e₀ := scalarFunctionCochainEquiv f k U 0
  have hx : D1 f₀ U₀ (e x.val) = 0 := by
    rw [← scalarTotalTwoEquiv_D1, show (D1 f U).baseChange k x.val = 0 from x.property, map_zero]
  let x₀ : cocycles f₀ U₀ := ⟨e x.val, hx⟩
  let q := (boundaries f₀ U₀).mkQ
  obtain ⟨t, ht⟩ := (scalarDeRhamH1Map_bijective_of_inversion_cover B U k β hβ hInv).surjective
    (q x₀)
  obtain ⟨c, hc⟩ := quotientTensor_unit_surjective R (H1 f U) (IsLocalRing.maximalIdeal R) t
  obtain ⟨z, rfl⟩ := (boundaries f U).mkQ_surjective c
  change (1 : k) ⊗ₜ[R] ((boundaries f U).mkQ z) = t at hc
  rw [← hc, scalarDeRhamH1Map_tmul, one_smul, scalarPullbackH1_class] at ht
  have hδ : q (x₀ - scalarDeRhamCocycle f k U z) = 0 := by
    rw [map_sub, ht, sub_self]
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hδ
  have hb' : D0 f₀ U₀ b = e x.val - scalarTotalOne f k U z.val := congrArg Subtype.val hb
  refine ⟨z, e₀.symm b, e.injective ?_⟩
  rw [map_add, residueCycleReduction_val, scalarTotalOneEquiv_tmul, one_smul,
    scalarTotalOneEquiv_D0, LinearEquiv.apply_symm_apply, hb', add_sub_cancel]

/-- The degree-one and degree-two cochains on an abelian scheme over a
local Artinian base are flat for any finite affine cover. -/
lemma deRhamCochains_flat :
    Module.Flat R (C1 f U) ∧ Module.Flat R (C2 f U) := by
  obtain ⟨κ, hκ, E, _⟩ := exists_hodgeFrame_closed B U
  let := hκ
  let order : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  have flatSections {p : ℕ} (σ : Fin (p + 1) → U.I₀) : Module.Flat R (tupleSections f U σ) :=
    RingHom.Smooth.flat (smooth_secHom (p := f) (isAffineOpen_inter f U σ))
  have flatOne (p : ℕ) : Module.Flat R (Cochains U (oneForms f) p) := by
    let A (σ : Fin (p + 1) → U.I₀) := tupleSections f U σ
    let C (σ : Fin (p + 1) → U.I₀) := Ω[(A σ)⁄R]
    let (σ : Fin (p + 1) → U.I₀) : Module.Free R (C σ) := by
      have : Module.Flat R (A σ) := flatSections σ
      have : Module.Free (A σ) (C σ) :=
        Module.Free.of_basis (hodgeOneBasis f E _ (isAffineOpen_inter f U σ))
      have : Module.Flat R (C σ) := Module.Flat.trans R (A σ) (C σ)
      exact free_of_flat_artinian
    change Module.Flat R (∀ σ, C σ)
    infer_instance
  have flatTwo : Module.Flat R (Cochains U (twoForms f) 0) := by
    let A (σ : Fin 1 → U.I₀) := tupleSections f U σ
    let C (σ : Fin 1 → U.I₀) := RelativeForms.Two R (A σ)
    let (σ : Fin 1 → U.I₀) : Module.Free R (C σ) := by
      have : Module.Flat R (A σ) := flatSections σ
      have : Module.Free (A σ) (C σ) :=
        Module.Free.of_basis (hodgeTwoBasis f E _ (isAffineOpen_inter f U σ))
      have : Module.Flat R (C σ) := Module.Flat.trans R (A σ) (C σ)
      exact free_of_flat_artinian
    change Module.Flat R (∀ σ, C σ)
    infer_instance
  have (p : ℕ) : Module.Free R (Cochains U (functions f) p) := by
    have := functionCochain_flat B U p
    exact free_of_flat_artinian
  have (p : ℕ) : Module.Free R (Cochains U (oneForms f) p) := by
    have := flatOne p
    exact free_of_flat_artinian
  have : Module.Free R (Cochains U (twoForms f) 0) := free_of_flat_artinian
  constructor <;> infer_instance

/-- In total degrees zero and one, the actual differential images split
in their target cochain modules. -/
theorem splitDeRhamDifferentialImages
    (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ ι[B.X].left ⁻¹ᵁ coverOpens U (β i))
    (hInv : Function.Involutive β) :
    (∃ r : C1 f U →ₗ[R] (D0 f U).range, r.comp (D0 f U).range.subtype = .id) ∧
      (∃ r : C2 f U →ₗ[R] (D1 f U).range, r.comp (D1 f U).range.subtype = .id) := by
  obtain ⟨h₁, h₂⟩ := deRhamCochains_flat B U
  exact ⟨splitImage_of_residueCycleReduction_surjective _ (deRhamResidueCyclesZero_surjective B U),
    splitImage_of_residueCycleReduction_surjective _ (deRhamResidueCyclesOne_surjective B U β hβ hInv)⟩

end Langlands.AbelianScheme
