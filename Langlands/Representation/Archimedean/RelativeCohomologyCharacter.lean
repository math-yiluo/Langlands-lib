import Langlands.Representation.Archimedean.CharacterVectors
import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Flat.Basic

/-! # The compatible central weight in relative cohomology -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V E Z : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [Group Z]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  (σ : Representation ℂ K E) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (z : Z →* K) (χ : Z →* ℂˣ)
  (hσ : ∀ a k, σ (z a) * σ k = σ k * σ (z a))
  (hτ : ∀ a x, σ (z a) * τ x = τ x * σ (z a))

local notation "Eχ" => characterVectors (σ.comp z) χ
local notation "σχ" => characterVectorsGroupAction (σ.comp z) χ σ hσ
local notation "τχ" => characterVectorsLieAction (σ.comp z) χ τ hτ

/-- The inclusion of the tensor product with the chosen coefficient character subspace. -/
def tensorCharacterInclusion : coefficientIntertwiners (ρ.tprod σχ) (lieTensorRepresentation π τχ)
    (ρ.tprod σ) (lieTensorRepresentation π τ) :=
  ⟨(Eχ).subtype.lTensor V, mem_coefficientIntertwiners.mpr (by
    constructor
    · intro k
      change ∀ t, (((Eχ).subtype.lTensor V).comp ((ρ.tprod σχ) k)) t =
        (((ρ.tprod σ) k).comp ((Eχ).subtype.lTensor V)) t
      apply LinearMap.congr_fun
      apply TensorProduct.ext'
      intro v e
      simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
        LinearMap.lTensor_tmul, Submodule.subtype_apply, characterVectorsGroupAction_coe]
    · intro x
      change ∀ t, (((Eχ).subtype.lTensor V).comp (lieTensorRepresentation π τχ x)) t =
        ((lieTensorRepresentation π τ x).comp ((Eχ).subtype.lTensor V)) t
      apply LinearMap.congr_fun
      apply TensorProduct.ext'
      intro v e
      simp only [LinearMap.comp_apply, lieTensorRepresentation_tmul, map_add,
        LinearMap.lTensor_tmul, Submodule.subtype_apply, characterVectorsLieAction_coe])⟩

private def tensorCoordinates {I : Type*} [DecidableEq I] (b : Module.Basis I ℂ V) (W : Type*)
    [AddCommGroup W] [Module ℂ W] : V ⊗[ℂ] W ≃ₗ[ℂ] I →₀ W :=
  (b.repr.rTensor W).trans (TensorProduct.finsuppScalarLeft ℂ W I)

@[simp] private theorem tensorCoordinates_tmul {I W : Type*} [DecidableEq I]
    [AddCommGroup W] [Module ℂ W] (b : Module.Basis I ℂ V) (v : V)
    (w : W) (i : I) : tensorCoordinates b W (v ⊗ₜ w) i = b.repr v i • w := by
  simp [tensorCoordinates, LinearEquiv.rTensor_tmul]

private theorem tensorCoordinates_lTensor {I W : Type*} [DecidableEq I]
    [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis I ℂ V) (f : W →ₗ[ℂ] E) (t : V ⊗[ℂ] W) (i : I) :
    tensorCoordinates b E (f.lTensor V t) i = f (tensorCoordinates b W t i) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => simp
  | add v w hv hw => simp only [map_add, Finsupp.add_apply, hv, hw]

private theorem coe_tensorAction_of_scalar (hρ : ∀ a v, ρ (z a) v = (↑((χ a)⁻¹) : ℂ) • v)
    (a : Z) (t : V ⊗[ℂ] E) :
    (ρ.tprod σ) (z a) t = (↑((χ a)⁻¹) : ℂ) • (σ (z a)).lTensor V t := by
  change (ρ.tprod σ) (z a) t = ((↑((χ a)⁻¹) : ℂ) • (σ (z a)).lTensor V) t
  apply LinearMap.congr_fun
  apply TensorProduct.ext'
  intro v e
  rw [Representation.tprod_apply, TensorProduct.map_tmul, hρ, LinearMap.smul_apply,
    LinearMap.lTensor_tmul, TensorProduct.smul_tmul']

private theorem mem_tensorCharacterRange_of_fixed
    (hρ : ∀ a v, ρ (z a) v = (↑((χ a)⁻¹) : ℂ) • v) (t : V ⊗[ℂ] E)
    (ht : ∀ a, (ρ.tprod σ) (z a) t = t) : t ∈ LinearMap.range ((Eχ).subtype.lTensor V) := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  have hw (i : _) : tensorCoordinates b E t i ∈ Eχ := by
    intro a
    change σ (z a) (tensorCoordinates b E t i) = (χ a : ℂ) • tensorCoordinates b E t i
    rw [← tensorCoordinates_lTensor]
    have he : (σ (z a)).lTensor V t = (χ a : ℂ) • t := by
      calc
        (σ (z a)).lTensor V t = (χ a : ℂ) • ((↑((χ a)⁻¹) : ℂ) • (σ (z a)).lTensor V t) := by
          rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
        _ = (χ a : ℂ) • t := by rw [← coe_tensorAction_of_scalar σ z χ hρ a t, ht a]
    rw [he, map_smul, Finsupp.smul_apply]
  have he : tensorCoordinates b E t ∈ Set.range (Finsupp.mapRange (Eχ).subtype (Eχ).subtype.map_zero) := by
    rw [Finsupp.range_mapRange]
    exact fun i => ⟨⟨_, hw i⟩, rfl⟩
  obtain ⟨f, hf⟩ := he
  refine ⟨(tensorCoordinates b Eχ).symm f, (tensorCoordinates b E).injective ?_⟩
  ext i
  rw [tensorCoordinates_lTensor, LinearEquiv.apply_symm_apply, ← hf, Finsupp.mapRange_apply]

section Lifting

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρX : Representation ℂ K X} {πX : L →ₗ⁅ℂ⁆ Module.End ℂ X}
  {ρY : Representation ℂ K Y} {πY : L →ₗ⁅ℂ⁆ Module.End ℂ Y}
  (f : coefficientIntertwiners ρX πX ρY πY)

private theorem cohomologyMap_surjective_of_lift_cocycles (hf : Function.Injective f.1) (q : ℕ)
    (h : ∀ (c : P.cocycles ρY πY q) x, c.1 x ∈ LinearMap.range f.1) :
    Function.Surjective (P.cohomologyMap f q) := by
  intro a
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  let c' := (LinearEquiv.ofInjective f.1 hf).symm.toLinearMap.compAlternatingMap
    (c.1.codRestrict (LinearMap.range f.1) (h c))
  have hc' (x : Fin q → L) : f.1 (c' x) = c.1 x :=
    LinearEquiv.ofInjective_symm_apply f.1 (h := hf) ⟨c.1 x, h c x⟩
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp f.2
  have hw : c' ∈ P.cocycles ρX πX q := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, LinearMap.mem_ker.mpr ?_⟩
    · intro x i hi
      apply hf
      rw [hc', map_zero, c.2.1.1.1 x i hi]
    · intro x hx y
      apply hf
      simpa only [hL, hc', map_sum] using c.2.1.1.2 x hx y
    · intro k x
      apply hf
      simpa only [hK, hc'] using c.2.1.2 k x
    · funext x
      apply hf
      have hc0 := congrFun (LinearMap.mem_ker.mp c.2.2) x
      simpa only [chevalleyEilenbergDifferential_apply, map_add, map_sum, map_zsmul, hL, hc',
        Pi.zero_apply, map_zero] using hc0
  refine ⟨(P.coboundaries ρX πX q).mkQ ⟨c', hw⟩, ?_⟩
  change (P.coboundaries ρY πY q).mkQ ⟨f.1.compAlternatingMap c', _⟩ =
    (P.coboundaries ρY πY q).mkQ c
  apply congrArg (P.coboundaries ρY πY q).mkQ
  exact Subtype.ext (AlternatingMap.ext hc')

end Lifting

/-- The map in relative cohomology induced by inclusion of the chosen coefficient weight. -/
def tensorCohomologyCharacterMap (q : ℕ) :
    P.tensorCohomology ρ π σχ τχ q →ₗ[ℂ] P.tensorCohomology ρ π σ τ q :=
  P.cohomologyMap (tensorCharacterInclusion σ τ z χ hσ hτ) q

/-- If the left factor has character `χ⁻¹` and the central adjoint action is trivial,
all classes have a representative with the right factor in its `χ`-space. -/
theorem tensorCohomologyCharacterMap_surjective
    (had : ∀ a x, P.ad (z a) x = x)
    (hρ : ∀ a v, ρ (z a) v = (↑((χ a)⁻¹) : ℂ) • v) (q : ℕ) :
    Function.Surjective (P.tensorCohomologyCharacterMap σ τ z χ hσ hτ (ρ := ρ) (π := π) q) := by
  apply cohomologyMap_surjective_of_lift_cocycles
  · exact Module.Flat.lTensor_preserves_injective_linearMap (Eχ).subtype Subtype.val_injective
  · intro c x
    refine mem_tensorCharacterRange_of_fixed σ z χ hρ (c.1 x) (fun a => ?_)
    have he := c.2.1.2 (z a) x
    simpa only [had] using he.symm

end Langlands.Archimedean.HarishChandraPair
