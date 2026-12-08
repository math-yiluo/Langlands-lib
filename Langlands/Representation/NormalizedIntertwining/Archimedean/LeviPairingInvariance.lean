import Langlands.Representation.NormalizedIntertwining.Archimedean.Adjoint
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv

/-! # Invariance identities on the compact-finite Levi product -/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π π' : Blocks F B}

/-- The pure products determine a sesquilinear pairing on the compact-finite Levi spans. -/
theorem leviPairing_eq_on_span
    {H H' : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ}
    (h : ∀ v w, H (kFiniteProduct π v) (kFiniteProduct π' w) =
      H' (kFiniteProduct π v) (kFiniteProduct π' w))
    {φ ψ : B.Levi F → ℂ} (hφ : φ ∈ kFiniteLeviProduct π) (hψ : ψ ∈ kFiniteLeviProduct π') :
    H φ ψ = H' φ ψ := by
  have hp (v : ∀ i, (π i).KFinite) :
      H (kFiniteProduct π v) ψ = H' (kFiniteProduct π v) ψ := by
    induction hψ using Submodule.span_induction with
    | mem _ hw => obtain ⟨w, rfl⟩ := hw; exact h v w
    | zero => simp only [map_zero]
    | add _ _ _ _ hx hy => simp only [map_add, hx, hy]
    | smul _ _ _ hx => simp only [map_smul, hx]
  induction hφ using Submodule.span_induction with
  | mem _ hv => obtain ⟨v, rfl⟩ := hv; exact hp v
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add _ _ _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul _ _ _ hx => simp only [map_smulₛₗ, LinearMap.smul_apply, hx]

variable {H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ}
  {Q : ∀ i, (π i).KFinite →ₗ⋆[ℂ] (π' i).KFinite →ₗ[ℂ] ℂ}
  (hH : ∀ v w, H (kFiniteProduct π v) (kFiniteProduct π' w) = ∏ i, Q i (v i) (w i))

include hH in
/-- Compact invariance of the factor pairings gives invariance under simultaneous right
translation by the block compact group on the realized Levi products. -/
theorem leviPairing_compact
    (hQ : ∀ i q v w, Q i ((π i).gkRep q v) ((π' i).gkRep q w) = Q i v w)
    (q : ∀ i, Matrix.unitaryGroup (Fin (B.size i)) F)
    {φ ψ : B.Levi F → ℂ} (hφ : φ ∈ kFiniteLeviProduct π) (hψ : ψ ∈ kFiniteLeviProduct π') :
    H (fun m => φ (m * fun i => Unitary.toUnits (q i)))
      (fun m => ψ (m * fun i => Unitary.toUnits (q i))) = H φ ψ := by
  let R : (B.Levi F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) :=
    Whittaker.rightTranslation ℂ (B.Levi F) (fun i => Unitary.toUnits (q i))
  change ((H.compl₂ R).comp R) φ ψ = H φ ψ
  apply leviPairing_eq_on_span _ hφ hψ
  intro v w
  change H (kFiniteProduct π (fun i => (π i).gkRep (q i) (v i)))
    (kFiniteProduct π' (fun i => (π' i).gkRep (q i) (w i))) = _
  simp only [hH, hQ]

/-- Extend a real right derivative on the compact-finite vectors to an operator on all block
functions. Its restriction to the compact-finite vectors is independent of the extension. -/
def blockDerivativeExtension {d : ℕ} (b : Block F d) (X : Matrix (Fin d) (Fin d) F) :
    (Langlands.GeneralLinear d F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear d F → ℂ) :=
  extendLinear b.KFinite (b.KFinite.subtype.comp (b.gkLie (1 ⊗ₜ X)))

private theorem coordApply_blockDerivative_product (i : Fin B.length)
    (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) (v : ∀ j, (π j).KFinite) :
    coordApply i (blockDerivativeExtension (π i) X) (kFiniteProduct π v) =
      kFiniteProduct π (Function.update v i ((π i).gkLie (1 ⊗ₜ X) (v i))) := by
  change coordApply i _ (prodFun fun j => (v j : Langlands.GeneralLinear (B.size j) F → ℂ)) = _
  rw [coordApply_prodFun]
  change prodFun _ = prodFun _
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self, blockDerivativeExtension, extendLinear_apply,
      LinearMap.comp_apply, Submodule.subtype_apply]
  · simp only [Function.update_of_ne hj]

include hH in
/-- Skewness of a real infinitesimal action in a factor gives skewness of the partial
right derivative in the corresponding Levi variable. -/
theorem leviPairing_skew_coordApply (i : Fin B.length)
    (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F)
    (hQ : ∀ v w, Q i ((π i).gkLie (1 ⊗ₜ X) v) w + Q i v ((π' i).gkLie (1 ⊗ₜ X) w) = 0)
    {φ ψ : B.Levi F → ℂ} (hφ : φ ∈ kFiniteLeviProduct π) (hψ : ψ ∈ kFiniteLeviProduct π') :
    H (coordApply i (blockDerivativeExtension (π i) X) φ) ψ +
      H φ (coordApply i (blockDerivativeExtension (π' i) X) ψ) = 0 := by
  let D := coordApply i (blockDerivativeExtension (π i) X)
  let D' := coordApply i (blockDerivativeExtension (π' i) X)
  change (H.comp D + H.compl₂ D') φ ψ = (0 : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ) φ ψ
  apply leviPairing_eq_on_span _ hφ hψ
  intro v w
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
    LinearMap.zero_apply, D, D', coordApply_blockDerivative_product, hH]
  let a := fun j => Q j (v j) (w j)
  have hl (vi : (π i).KFinite) :
      (∏ j, Q j (Function.update v i vi j) (w j)) =
        Q i vi (w i) * ∏ j ∈ Finset.univ.erase i, a j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hr (wi : (π' i).KFinite) :
      (∏ j, Q j (v j) (Function.update w i wi j)) =
        Q i (v i) wi * ∏ j ∈ Finset.univ.erase i, a j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hl, hr, ← add_mul, hQ, zero_mul]

end Langlands.NormalizedIntertwining.Archimedean
