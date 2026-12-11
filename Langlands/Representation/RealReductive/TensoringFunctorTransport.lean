import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Representation.RealReductive.TensoringFunctor

/-! # Transport of the tensoring functor -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.LieEnvelopingEquiv (enveloping center)

variable {L L' : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']

local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- Transport a function on the center along the enveloping equivalence of a Lie equivalence. -/
def transportCentralCharacter (j : L ≃ₗ⁅ℂ⁆ L')
    (χ : Subalgebra.center ℂ (U L) → ℂ) : Subalgebra.center ℂ (U L') → ℂ :=
  χ ∘ (center (enveloping j)).symm

@[simp] theorem transportCentralCharacter_apply_center (j : L ≃ₗ⁅ℂ⁆ L')
    (χ : Subalgebra.center ℂ (U L) → ℂ) (z : Subalgebra.center ℂ (U L)) :
    transportCentralCharacter j χ (center (enveloping j) z) = χ z :=
  congrArg χ ((center (enveloping j)).symm_apply_apply z)

section EnvelopingAction

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {d' : L' →ₗ⁅ℂ⁆ Module.End ℂ V'}
  (j : L ≃ₗ⁅ℂ⁆ L') (E : V ≃ₗ[ℂ] V')
  (h : ∀ (Y : L) (v : V), E (d Y v) = d' (j Y) (E v))

include h in
/-- Intertwining on the Lie algebra extends to the enveloping algebra. -/
theorem lift_enveloping_eq_of_intertwines :
    (UniversalEnvelopingAlgebra.lift ℂ d').comp (enveloping j).toAlgHom =
      (E.conjAlgEquiv ℂ).toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ d) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun Y => LinearMap.ext fun v' => ?_
  obtain ⟨v, rfl⟩ := E.surjective v'
  change UniversalEnvelopingAlgebra.lift ℂ d'
      (enveloping j (UniversalEnvelopingAlgebra.ι ℂ Y)) (E v) =
    (E.conjAlgEquiv ℂ) (UniversalEnvelopingAlgebra.lift ℂ d (UniversalEnvelopingAlgebra.ι ℂ Y))
      (E v)
  simp only [Langlands.Algebra.LieEnvelopingEquiv.enveloping_generator,
    UniversalEnvelopingAlgebra.lift_ι_apply, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact (h Y v).symm

include h in
theorem lift_enveloping_apply_of_intertwines (z : U L) (v : V) :
    E (UniversalEnvelopingAlgebra.lift ℂ d z v) =
      UniversalEnvelopingAlgebra.lift ℂ d' (enveloping j z) (E v) := by
  have hz := DFunLike.congr_fun (lift_enveloping_eq_of_intertwines j E h) z
  have hv := DFunLike.congr_fun hz (E v)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using hv.symm

include h in
/-- The generalized central eigenspace is carried onto the eigenspace for the transported
central character. -/
theorem mem_generalizedEigenspace_transport_iff
    (χ : Subalgebra.center ℂ (U L) → ℂ) (v : V) :
    E v ∈ generalizedEigenspace d' (transportCentralCharacter j χ) ↔
      v ∈ generalizedEigenspace d χ := by
  let C := center (enveloping j)
  have hPow (z : Subalgebra.center ℂ (U L)) (n : ℕ) :
      ((UniversalEnvelopingAlgebra.lift ℂ d' (C z).val -
          transportCentralCharacter j χ (C z) • (1 : Module.End ℂ V')) ^ n) (E v) =
        E (((UniversalEnvelopingAlgebra.lift ℂ d z.val -
          χ z • (1 : Module.End ℂ V)) ^ n) v) := by
    have hz := DFunLike.congr_fun (lift_enveloping_eq_of_intertwines j E h) z.val
    change UniversalEnvelopingAlgebra.lift ℂ d' (C z).val =
      (E.conjAlgEquiv ℂ) (UniversalEnvelopingAlgebra.lift ℂ d z.val) at hz
    rw [hz, transportCentralCharacter_apply_center, ← map_one (E.conjAlgEquiv ℂ),
      ← map_smul (E.conjAlgEquiv ℂ), ← map_sub (E.conjAlgEquiv ℂ), ← map_pow]
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  rw [mem_generalizedEigenspace, mem_generalizedEigenspace]
  constructor
  · intro hm z
    obtain ⟨n, hn⟩ := hm (C z)
    rw [hPow, ← map_zero E] at hn
    exact ⟨n, E.injective hn⟩
  · intro hm z'
    obtain ⟨z, rfl⟩ := C.surjective z'
    obtain ⟨n, hn⟩ := hm z
    exact ⟨n, by rw [hPow, hn, map_zero]⟩

end EnvelopingAction

variable {K K' : Type*} [Group K] [Group K']
  {V X F V' X' F' : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup X'] [Module ℂ X'] [AddCommGroup F'] [Module ℂ F']
  {ρ : Representation ℂ K V} {ρX : Representation ℂ K X} {ρF : Representation ℂ K F}
  {ρ' : Representation ℂ K' V'} {ρX' : Representation ℂ K' X'} {ρF' : Representation ℂ K' F'}
  {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {dX : L →ₗ⁅ℂ⁆ Module.End ℂ X} {dF : L →ₗ⁅ℂ⁆ Module.End ℂ F}
  {d' : L' →ₗ⁅ℂ⁆ Module.End ℂ V'} {dX' : L' →ₗ⁅ℂ⁆ Module.End ℂ X'}
  {dF' : L' →ₗ⁅ℂ⁆ Module.End ℂ F'} {χ : Subalgebra.center ℂ (U L) → ℂ}

/-- Tensoring images are preserved by equivalent group and Lie actions on the three spaces. -/
theorem IsTensoringImage.of_intertwines (h : IsTensoringImage ρ d ρX dX ρF dF χ)
    (i : K ≃* K') (j : L ≃ₗ⁅ℂ⁆ L')
    (A : V ≃ₗ[ℂ] V') (B : X ≃ₗ[ℂ] X') (D : F ≃ₗ[ℂ] F')
    (hV : ∀ (k : K) (v : V), A (ρ k v) = ρ' (i k) (A v))
    (hX : ∀ (k : K) (x : X), B (ρX k x) = ρX' (i k) (B x))
    (hF : ∀ (k : K) (f : F), D (ρF k f) = ρF' (i k) (D f))
    (hdV : ∀ (Y : L) (v : V), A (d Y v) = d' (j Y) (A v))
    (hdX : ∀ (Y : L) (x : X), B (dX Y x) = dX' (j Y) (B x))
    (hdF : ∀ (Y : L) (f : F), D (dF Y f) = dF' (j Y) (D f)) :
    IsTensoringImage ρ' d' ρX' dX' ρF' dF' (transportCentralCharacter j χ) := by
  obtain ⟨T, hInj, hK, hLie, hRange⟩ := h
  let E := TensorProduct.congr B D
  have hTensorK (k : K) (t : X ⊗[ℂ] F) :
      E (tensorKRepresentation ρX ρF k t) =
        tensorKRepresentation ρX' ρF' (i k) (E t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x f =>
        simp only [E, tensorKRepresentation_tmul, TensorProduct.congr_tmul, hX, hF]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hTensorLie (Y : L) (t : X ⊗[ℂ] F) :
      E (tensorLieAction dX dF Y t) = tensorLieAction dX' dF' (j Y) (E t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x f =>
        simp only [E, tensorLieAction_tmul, map_add, TensorProduct.congr_tmul, hdX, hdF]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨E.toLinearMap.comp (T.comp A.symm.toLinearMap),
    E.injective.comp (hInj.comp A.symm.injective), ?_, ?_, ?_⟩
  · intro k' v'
    obtain ⟨k, rfl⟩ := i.surjective k'
    obtain ⟨v, rfl⟩ := A.surjective v'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hV, LinearEquiv.symm_apply_apply,
      hK, hTensorK]
  · intro Y' v'
    obtain ⟨Y, rfl⟩ := j.surjective Y'
    obtain ⟨v, rfl⟩ := A.surjective v'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LieEquiv.coe_coe, ← hdV,
      LinearEquiv.symm_apply_apply, hLie, hTensorLie]
  · rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.mpr A.symm.surjective,
      Submodule.map_top, hRange]
    ext t'
    obtain ⟨t, rfl⟩ := E.surjective t'
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using
      (mem_generalizedEigenspace_transport_iff j E hTensorLie χ t).symm

end Langlands.RealReductive
