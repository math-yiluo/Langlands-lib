import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.TensoringFunctor

/-! # Transport of a tensoring image under Lie and module equivalences -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open UniversalEnvelopingAlgebra

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ

variable {L L' : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']

/-- The bijection on enveloping centers induced by a Lie equivalence. -/
def envelopingCenterEquiv (a : L' ≃ₗ⁅ℂ⁆ L) : Subalgebra.center ℂ (U L') ≃
    Subalgebra.center ℂ (U L) where
  toFun z := ⟨envelopingHom a.toLieHom z, envelopingHom_mem_center a z.2⟩
  invFun z := ⟨envelopingHom a.symm.toLieHom z, envelopingHom_mem_center a.symm z.2⟩
  left_inv z := Subtype.ext (envelopingHom_symm_apply a.symm (z : U L'))
  right_inv z := Subtype.ext (envelopingHom_symm_apply a (z : U L))

section Eigenspace

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {d' : L' →ₗ⁅ℂ⁆ Module.End ℂ V'}
  (a : L' ≃ₗ⁅ℂ⁆ L) (f : V' →ₗ[ℂ] V)
  (hf : ∀ Y x, f (d' Y x) = d (a Y) (f x))

include hf in
private theorem map_shifted_enveloping_pow (u : U L') (c : ℂ) (n : ℕ) (x : V') :
    f (((lift ℂ d' u - c • 1) ^ n) x) =
      ((lift ℂ d (envelopingHom a.toLieHom u) - c • 1) ^ n) (f x) := by
  induction n generalizing x with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_apply, ih]
    congr 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul]
    rw [lift_apply_map_of_intertwines d' (d.comp a.toLieHom) f hf, lift_comp_apply]

include hf in
/-- An injective intertwiner detects membership in the generalized eigenspace
for the transported central character. -/
theorem mem_generalizedEigenspace_iff_of_intertwines (hInj : Function.Injective f)
    {χ : Subalgebra.center ℂ (U L) → ℂ} (x : V') :
    x ∈ generalizedEigenspace d' (χ ∘ envelopingCenterEquiv a) ↔
      f x ∈ generalizedEigenspace d χ := by
  rw [mem_generalizedEigenspace, mem_generalizedEigenspace]
  constructor
  · intro hx z
    obtain ⟨z', rfl⟩ := (envelopingCenterEquiv a).surjective z
    obtain ⟨n, hn⟩ := hx z'
    simp only [Function.comp_apply] at hn
    refine ⟨n, ?_⟩
    change ((lift ℂ d (envelopingHom a.toLieHom z') -
      χ (envelopingCenterEquiv a z') • 1) ^ n) (f x) = 0
    rw [← map_shifted_enveloping_pow a f hf, hn, map_zero]
  · intro hx z
    obtain ⟨n, hn⟩ := hx (envelopingCenterEquiv a z)
    refine ⟨n, hInj ?_⟩
    rw [map_zero, map_shifted_enveloping_pow a f hf]
    exact hn

end Eigenspace

section Tensoring

variable {K K' : Type*} [Group K] [Group K']
  {V X F V' X' F' : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup X'] [Module ℂ X'] [AddCommGroup F'] [Module ℂ F']
  {ρ : Representation ℂ K V} {ρX : Representation ℂ K X} {ρF : Representation ℂ K F}
  {ρ' : Representation ℂ K' V'} {ρX' : Representation ℂ K' X'} {ρF' : Representation ℂ K' F'}
  {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {dX : L →ₗ⁅ℂ⁆ Module.End ℂ X}
  {dF : L →ₗ⁅ℂ⁆ Module.End ℂ F}
  {d' : L' →ₗ⁅ℂ⁆ Module.End ℂ V'} {dX' : L' →ₗ⁅ℂ⁆ Module.End ℂ X'}
  {dF' : L' →ₗ⁅ℂ⁆ Module.End ℂ F'}
  {χ : Subalgebra.center ℂ (U L) → ℂ}

/-- Transport a tensoring image through the module equivalences and the
induced change of central character. -/
theorem IsTensoringImage.transport
    (hT : IsTensoringImage ρ d ρX dX ρF dF χ) (b : K' → K) (a : L' ≃ₗ⁅ℂ⁆ L)
    (e : V' ≃ₗ[ℂ] V) (eX : X' ≃ₗ[ℂ] X) (eF : F' ≃ₗ[ℂ] F)
    (heK : ∀ k x, e (ρ' k x) = ρ (b k) (e x))
    (hXK : ∀ k x, eX (ρX' k x) = ρX (b k) (eX x))
    (hFK : ∀ k x, eF (ρF' k x) = ρF (b k) (eF x))
    (heL : ∀ Y x, e (d' Y x) = d (a Y) (e x))
    (hXL : ∀ Y x, eX (dX' Y x) = dX (a Y) (eX x))
    (hFL : ∀ Y x, eF (dF' Y x) = dF (a Y) (eF x)) :
    IsTensoringImage ρ' d' ρX' dX' ρF' dF' (χ ∘ envelopingCenterEquiv a) := by
  let eT := TensorProduct.congr eX eF
  have hTK (k : K') (x : X' ⊗[ℂ] F') :
      eT (tensorKRepresentation ρX' ρF' k x) =
        tensorKRepresentation ρX ρF (b k) (eT x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [eT, tensorKRepresentation_tmul, TensorProduct.congr_tmul, hXK, hFK]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hTL (Y : L') (x : X' ⊗[ℂ] F') :
      eT (tensorLieAction dX' dF' Y x) = tensorLieAction dX dF (a Y) (eT x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [eT, tensorLieAction_tmul, map_add, TensorProduct.congr_tmul, hXL, hFL]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨T, hInj, hInterK, hInterL, hRange⟩ := hT
  let T' := eT.symm.toLinearMap.comp (T.comp e.toLinearMap)
  refine ⟨T', eT.symm.injective.comp (hInj.comp e.injective), ?_, ?_, ?_⟩
  · intro k x
    apply eT.injective
    simp only [T', LinearMap.comp_apply, LinearEquiv.coe_coe, eT.apply_symm_apply, hTK, heK, hInterK]
  · intro Y x
    apply eT.injective
    simp only [T', LinearMap.comp_apply, LinearEquiv.coe_coe, eT.apply_symm_apply, hTL, heL, hInterL]
  · ext x
    rw [mem_generalizedEigenspace_iff_of_intertwines a eT.toLinearMap hTL eT.injective, ← hRange]
    change x ∈ LinearMap.range T' ↔ eT x ∈ LinearMap.range T
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e y, (eT.apply_symm_apply _).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, eT.injective ?_⟩
      simpa only [T', LinearMap.comp_apply, LinearEquiv.coe_coe, eT.apply_symm_apply,
        e.apply_symm_apply] using hy

end Tensoring

end Langlands.RealReductive
