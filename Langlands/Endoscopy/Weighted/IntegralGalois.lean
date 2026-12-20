import Langlands.Endoscopy.Weighted.GaloisFrobenius
import Langlands.Endoscopy.Weighted.PeriodicAffine

/-! # The actual Galois action on unramified integral points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified
open _root_.AlgebraicGeometry Langlands.BaseChange.Unitary Langlands.LocalGalois
open Langlands.LocalGalois.Separable Langlands.LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Langlands.GroupScheme.Lie IsLocalRing Filter
open Langlands.GroupScheme.Descent.FiniteUnramified (fixedFieldIntegerAut)
open scoped CategoryTheory.MonObj Topology

universe u
variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)
local notation "𝔄" => (fixedFieldIntegers K)
local instance : Algebra 𝒪[K] 𝔄 := Valuation.HasExtension.instAlgebraInteger
  (vR := ValuativeRel.valuation K) (vA := fixedFieldValuation K)

/-- Restrict the separable Galois action to the unramified integers. -/
def integerAction (σ : Γ) : 𝔄 →ₐ[𝒪[K]] 𝔄 where
  __ := (fixedFieldIntegerAut K (σ.restrictNormal (inertiaFixedField K))).toRingHom
  commutes' x := Subtype.ext ((σ.restrictNormal (inertiaFixedField K)).commutes (x : K))

theorem integerAction_coe (σ : Γ) (x : 𝔄) :
    ((integerAction K σ x : inertiaFixedField K) : Ω) = σ (x.val : Ω) :=
  σ.restrictNormal_commutes (inertiaFixedField K) x.val

theorem integerAction_ext {x y : 𝔄} (h : (x.val : Ω) = (y.val : Ω)) : x = y :=
  Subtype.ext (Subtype.ext h)

theorem integerAction_inert {σ : Γ} (h : σ ∈ separableInertia K) :
    integerAction K σ = AlgHom.id 𝒪[K] 𝔄 := by
  refine AlgHom.ext fun x => integerAction_ext K ?_
  rw [integerAction_coe]
  exact (mem_inertiaFixedField_iff K _).mp x.val.property σ h

theorem integerAction_mul (σ τ : Γ) :
    integerAction K (σ * τ) = (integerAction K σ).comp (integerAction K τ) := by
  refine AlgHom.ext fun x => integerAction_ext K ?_
  rw [AlgHom.comp_apply, integerAction_coe, integerAction_coe, integerAction_coe, AlgEquiv.mul_apply]

theorem integerAction_lc (x : 𝔄) : IsLocallyConstant (fun σ => integerAction K σ x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
  intro σ
  have ho := (stabilizer_isOpen_of_isIntegral (K := K) (x.val : Ω)).preimage
    (show Continuous (fun τ : Γ => σ⁻¹ * τ) from continuous_const.mul continuous_id)
  have hσ : σ ∈ (fun τ : Γ => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer Γ (x.val : Ω) : Set Γ) := by
    simp
  filter_upwards [ho.mem_nhds hσ] with τ ht
  change σ.symm (τ (x.val : Ω)) = (x.val : Ω) at ht
  apply integerAction_ext K
  rw [integerAction_coe, integerAction_coe]
  exact σ.symm_apply_eq.mp ht

variable (φ : SeparableClosure K ≃ₐ[K] SeparableClosure K)
  (hφ : SepClosed.absoluteResidueHom K (SeparableClosure K) φ =
    Galois.FiniteField.arithmeticFrobenius 𝓀[K])

section Restriction
local instance : NontriviallyNormedField K := localNormedField K
local instance : IsUltrametricDist K := localNormedField_ultrametric K
local instance : CompleteSpace K := localNormedField_complete K
local instance : Finite (ResidueField (baseIntegers K)) := localResidue_finite K

include hφ in
theorem restrict_arithmetic : AlgEquiv.restrictNormal φ (inertiaFixedField K) =
    (exists_fixedField_arithmeticFrobenius K).choose := by
  apply fixedField_residueHom_injective K
  apply AlgEquiv.ext
  intro y
  let E := inertiaFixedField K
  have lhs : residueHom K E (AlgEquiv.restrictNormal φ E) y = y ^ Nat.card 𝓀[K] := by
    apply (residueInclusion K Ω E).injective
    change residueInclusion K Ω E (residueHom K E (φ.restrictNormal E) y) =
      residueInclusion K Ω E (y ^ Nat.card 𝓀[K])
    rw [residueHom_restrict, map_pow]
    let e := SepClosed.residueClosureEquiv K Ω
    let x := residueInclusion K Ω E y
    apply e.injective
    rw [map_pow]
    have h := congrArg (fun g : Gal(AlgebraicClosure 𝓀[K]/𝓀[K]) => g (e x)) hφ
    change e (residueHom K Ω φ (e.symm (e x))) =
      Galois.FiniteField.arithmetic 𝓀[K] (AlgebraicClosure 𝓀[K]) (e x) at h
    rw [e.symm_apply_apply] at h
    exact h.trans (Galois.FiniteField.arithmetic_apply _ _ _)
  refine lhs.trans ?_
  obtain ⟨z, rfl⟩ := residue_surjective y
  obtain ⟨x, rfl⟩ := (fixedFieldIntegersEquiv K).surjective z
  have h := congrArg (ResidueField.mapEquiv (fixedFieldIntegersEquiv K))
    ((exists_fixedField_arithmeticFrobenius K).choose_spec.2 x)
  rw [map_pow, ResidueField.mapEquiv_apply, ResidueField.map_residue,
    ResidueField.mapEquiv_apply, ResidueField.map_residue] at h
  rw [residueHom_apply]
  exact h.symm
end Restriction

include hφ in
theorem completion_frobenius : (integerToCompletion K).comp (integerAction K φ) =
    (arithmeticFrobenius K).toAlgHom.comp (integerToCompletion K) := by
  apply AlgHom.ext
  intro x
  change algebraMap 𝔄 (Integers K) (fixedFieldIntegerAut K
    (AlgEquiv.restrictNormal φ (inertiaFixedField K)) x)
    = arithmeticFrobenius K (algebraMap 𝔄 (Integers K) x)
  rw [restrict_arithmetic K φ hφ]
  exact (integerAut_algebraMap K _ x).symm

variable (G : GroupScheme (Spec (CommRingCat.of 𝒪[K])))

set_option maxHeartbeats 800000 in

/-- The coefficient action on the points of the integral model. -/
def pointAction : Γ →* MulAut (AffinePoints G 𝔄) where
  toFun σ :=
    { toFun := affineMap G (integerAction K σ)
      invFun := affineMap G (integerAction K σ⁻¹)
      left_inv := fun x => by
        rw [← affineMap_comp, ← integerAction_mul, inv_mul_cancel,
          integerAction_inert K (separableInertia K).one_mem, affineMap_id]
      right_inv := fun x => by
        rw [← affineMap_comp, ← integerAction_mul, mul_inv_cancel,
          integerAction_inert K (separableInertia K).one_mem, affineMap_id]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun x => by
    change affineMap G (integerAction K 1) x = x
    rw [integerAction_inert K (separableInertia K).one_mem, affineMap_id]
  map_mul' σ τ := MulEquiv.ext fun x => by
    change affineMap G (integerAction K (σ * τ)) x = _
    rw [integerAction_mul, affineMap_comp]
    rfl

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

theorem pointAction_lc (x : AffinePoints G 𝔄) :
    IsLocallyConstant (fun σ => pointAction K G σ x) := by
  have : Algebra.FiniteType (CommRingCat.of 𝒪[K]) (coordinateAlgebra G) :=
    coordinateAlgebraFiniteType G
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := CommRingCat.of 𝒪[K]) (A := coordinateAlgebra G)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
  intro σ
  have he : ∀ᶠ τ in 𝓝 σ, ∀ c ∈ s, integerAction K τ (pointCoordinates G x c) =
      integerAction K σ (pointCoordinates G x c) :=
    (eventually_all_finset s).mpr fun c _ =>
      (IsLocallyConstant.iff_eventually_eq _).mp (integerAction_lc K (pointCoordinates G x c)) σ
  filter_upwards [he] with τ ht
  change affineMap G (integerAction K τ) x = affineMap G (integerAction K σ) x
  apply (pointCoordinates G).injective
  rw [pointCoordinates_naturality, pointCoordinates_naturality]
  exact AlgHom.ext_of_adjoin_eq_top hs ht

/-- Integral Frobenius for the canonical Galois action and completion map. -/
def integralGalois : IntegralFrobenius Γ (AffinePoints G 𝔄)
    (integralPointArithmeticFrobenius K G) where
  act := pointAction K G
  inertia := separableInertia K
  φ := φ
  dense := FrobeniusDegrees.powers_dense K Ω φ hφ
  inert := fun i hi x => by
    change affineMap G (integerAction K i) x = x
    rw [integerAction_inert K hi, affineMap_id]
  lc := pointAction_lc K G
  embed := affineMap G (integerToCompletion K)
  injective := injective_affine G _ (completion_injective K)
  frobenius := fun x => by
    change affineMap G (integerToCompletion K) (affineMap G (integerAction K φ) x) = _
    rw [← affineMap_comp, completion_frobenius K φ hφ, affineMap_comp]
    rfl
  periodic := fun x _ hm hx => descend_periodic K G x hm hx

/-- Integral unramified cocycles for a smooth affine model with connected
special fibre are coboundaries over the maximal unramified extension. -/
theorem integral_boundary [Smooth G.X.hom] [ConnectedSpace (integralSpecialFibre K G).X.left]
    (z : Γ → AffinePoints G 𝔄) (hz : IsLocallyConstant z)
    (hc : ∀ σ τ, z (σ * τ) = z σ * pointAction K G σ (z τ))
    (hi : ∀ σ ∈ separableInertia K, z σ = 1) :
    ∃ a, ∀ σ, z σ = a⁻¹ * pointAction K G σ a := by
  obtain ⟨φ, hφ⟩ := SepClosed.absoluteResidueHom_surjective K Ω
    (Galois.FiniteField.arithmeticFrobenius 𝓀[K])
  exact IntegralFrobenius.boundary_integral K G (integralGalois K φ hφ G) z hz hc hi

end Langlands.Endoscopy.Weighted.Unramified
