import Langlands.Representation.NormalizedIntertwining.Archimedean.Adjoint
import Langlands.Representation.Tensor.SmoothDualInjectivityProof
import Langlands.Representation.Unitary.ConjugateSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Sesquilinear pairings on the compact-finite Levi product

The algebraic tensor product of the compact-finite block spaces embeds in
functions on the Levi. Entrywise separating sesquilinear pairings induce a
separating pairing on the realized tensor products.
-/

noncomputable section

open scoped TensorProduct
open Module

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

section Pointwise

variable {ι : Type*} {X : ι → Type*}
  (V : ∀ i, Submodule ℂ (X i → ℂ))

private def evaluationDual (i : ι) : V i →ₗ[ℂ] Module.Dual ℂ (X i →₀ ℂ) :=
  ((Finsupp.basisSingleOne (R := ℂ) (ι := X i)).constr ℂ
    fun x => (LinearMap.proj x).comp (V i).subtype).flip

private theorem evaluationDual_basis (i : ι) (v : V i) (x : X i) :
    evaluationDual V i v (Finsupp.basisSingleOne x) = (v : X i → ℂ) x := by
  unfold evaluationDual
  rw [LinearMap.flip_apply, Basis.constr_basis]
  rfl

private theorem evaluationDual_injective (i : ι) : Function.Injective (evaluationDual V i) := by
  intro v w h
  apply Subtype.ext
  funext x
  rw [← evaluationDual_basis V i v x, ← evaluationDual_basis V i w x, h]

variable [Fintype ι]

private def pointwiseTensor : (⨂[ℂ] i, V i) →ₗ[ℂ] ((∀ i, X i) → ℂ) :=
  LinearMap.pi fun x =>
    (Module.Dual.eval ℂ _ (PiTensorProduct.tprod ℂ fun i => Finsupp.basisSingleOne (x i))).comp
      (PiTensorProduct.dualDistrib.comp (PiTensorProduct.map (evaluationDual V)))

private theorem pointwiseTensor_tprod (v : ∀ i, V i) (x : ∀ i, X i) :
    pointwiseTensor V (PiTensorProduct.tprod ℂ v) x = ∏ i, (v i : X i → ℂ) (x i) := by
  simp only [pointwiseTensor, LinearMap.pi_apply, LinearMap.comp_apply, Dual.eval_apply,
    PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply, evaluationDual_basis]

private theorem pointwiseTensor_injective : Function.Injective (pointwiseTensor V) := by
  intro u v h
  apply FiniteTensor.dualDistrib_comp_map_injective (evaluationDual V) (evaluationDual_injective V)
  apply (Basis.piTensorProduct (fun i => Finsupp.basisSingleOne (R := ℂ) (ι := X i))).ext
  intro x
  rw [Basis.piTensorProduct_apply]
  exact congrFun h x

end Pointwise

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem range_kFiniteTensor (π : Blocks F B) :
    LinearMap.range (pointwiseTensor fun i => (π i).KFinite) = kFiniteLeviProduct π := by
  rw [LinearMap.range_eq_map, ← PiTensorProduct.span_tprod_eq_top, Submodule.map_span]
  congr 1
  rw [← Set.range_comp]
  congr 1
  funext v m
  exact pointwiseTensor_tprod _ v m

/-- The tensor product of the compact-finite block modules, realized on the block Levi. -/
def kFiniteTensorEquiv (π : Blocks F B) :
    (⨂[ℂ] i, (π i).KFinite) ≃ₗ[ℂ] kFiniteLeviProduct π :=
  (LinearEquiv.ofInjective _ (pointwiseTensor_injective fun i => (π i).KFinite)).trans
    (LinearEquiv.ofEq _ _ (range_kFiniteTensor π))

@[simp]
theorem kFiniteTensorEquiv_tprod (π : Blocks F B) (v : ∀ i, (π i).KFinite) :
    ((kFiniteTensorEquiv π (PiTensorProduct.tprod ℂ v) : kFiniteLeviProduct π) : B.Levi F → ℂ) =
      kFiniteProduct π v := by
  funext m
  exact pointwiseTensor_tprod _ v m

section TensorPairing

variable {ι : Type*} [Fintype ι] {V W : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

private def tensorPairing (Q : ∀ i, V i →ₗ⋆[ℂ] W i →ₗ[ℂ] ℂ) :
    (⨂[ℂ] i, V i) →ₗ⋆[ℂ] (⨂[ℂ] i, W i) →ₗ[ℂ] ℂ :=
  PiTensorProduct.dualDistrib.comp (tensorConj Q)

private theorem tensorPairing_tprod (Q : ∀ i, V i →ₗ⋆[ℂ] W i →ₗ[ℂ] ℂ)
    (v : ∀ i, V i) (w : ∀ i, W i) :
    tensorPairing Q (PiTensorProduct.tprod ℂ v) (PiTensorProduct.tprod ℂ w) =
      ∏ i, Q i (v i) (w i) := by
  simp only [tensorPairing, LinearMap.comp_apply, tensorConj_tprod, PiTensorProduct.dualDistrib_apply]

private theorem tensorPairing_left (Q : ∀ i, V i →ₗ⋆[ℂ] W i →ₗ[ℂ] ℂ)
    (hQ : ∀ i, ∀ v, (∀ w, Q i v w = 0) → v = 0) :
    Function.Injective (tensorPairing Q) := by
  let E (i : ι) := ConjSpace.equiv (V i)
  let L (i : ι) : ConjSpace (V i) →ₗ[ℂ] Module.Dual ℂ (W i) :=
    (Q i).comp (E i).symm.toLinearMap
  have hL (i : ι) : Function.Injective (L i) := by
    apply ((injective_iff_map_eq_zero _).mpr ?_).comp (E i).symm.injective
    intro v hv
    exact hQ i v (fun w => LinearMap.congr_fun hv w)
  have he (v : ⨂[ℂ] i, V i) :
      tensorConj Q v = PiTensorProduct.map L (tensorConjEquiv E v) := by
    induction v using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      have ht : (fun i => L i (E i (v i))) = fun i => Q i (v i) := by
        funext i
        simp [L]
      simp only [map_smulₛₗ, tensorConj_tprod, tensorConjEquiv_tprod,
        PiTensorProduct.map_tprod, RingHom.id_apply, ht]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y h
  apply (tensorConjEquiv E).injective
  apply FiniteTensor.dualDistrib_comp_map_injective L hL
  simpa only [tensorPairing, LinearMap.comp_apply, he] using h

private def pairingAdjoint {A C : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup C] [Module ℂ C] (Q : A →ₗ⋆[ℂ] C →ₗ[ℂ] ℂ) : C →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ :=
  Q.flip.compr₂ₛₗ (starLinearEquiv ℂ (A := ℂ)).toLinearMap

private theorem tensorPairing_adjoint (Q : ∀ i, V i →ₗ⋆[ℂ] W i →ₗ[ℂ] ℂ)
    (v : ⨂[ℂ] i, V i) (w : ⨂[ℂ] i, W i) :
    tensorPairing (fun i => pairingAdjoint (Q i)) w v = star (tensorPairing Q v w) := by
  change tensorPairing (fun i => pairingAdjoint (Q i)) w v = pairingAdjoint (tensorPairing Q) w v
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c w =>
    induction v using PiTensorProduct.induction_on with
    | smul_tprod d v =>
      simp only [map_smulₛₗ, LinearMap.smul_apply, tensorPairing_tprod,
        pairingAdjoint, LinearMap.compr₂ₛₗ_apply, LinearMap.flip_apply,
        LinearEquiv.coe_coe, starLinearEquiv_apply, starRingEnd_apply, star_prod]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem tensorPairing_right (Q : ∀ i, V i →ₗ⋆[ℂ] W i →ₗ[ℂ] ℂ)
    (hQ : ∀ i, ∀ w, (∀ v, Q i v w = 0) → w = 0)
    (w : ⨂[ℂ] i, W i) (hw : ∀ v, tensorPairing Q v w = 0) : w = 0 := by
  have hQ' (i : ι) (w : W i) (hw : ∀ v, pairingAdjoint (Q i) w v = 0) : w = 0 := by
    apply hQ i w
    intro v
    exact star_eq_zero.mp (hw v)
  apply (injective_iff_map_eq_zero _).mp (tensorPairing_left _ hQ') w
  apply LinearMap.ext
  intro v
  rw [tensorPairing_adjoint, hw, star_zero, LinearMap.zero_apply]

end TensorPairing

/-- Pair the pure compact-finite Levi products entry by entry. The extended pairing separates
vectors on both sides when restricted to the compact-finite Levi products. -/
theorem exists_leviHermitianPairing (π π' : Blocks F B)
    (Q : ∀ i, (π i).KFinite →ₗ⋆[ℂ] (π' i).KFinite →ₗ[ℂ] ℂ)
    (hL : ∀ i, ∀ v, (∀ w, Q i v w = 0) → v = 0)
    (hR : ∀ i, ∀ w, (∀ v, Q i v w = 0) → w = 0) :
    ∃ H : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ,
      (∀ v w, H (kFiniteProduct π v) (kFiniteProduct π' w) = ∏ i, Q i (v i) (w i)) ∧
      (∀ v : kFiniteLeviProduct π, (∀ w : kFiniteLeviProduct π', H v w = 0) → v = 0) ∧
      (∀ w : kFiniteLeviProduct π', (∀ v : kFiniteLeviProduct π, H v w = 0) → w = 0) := by
  let E := kFiniteTensorEquiv π
  let E' := kFiniteTensorEquiv π'
  obtain ⟨p, hp⟩ := LinearMap.exists_extend (p := kFiniteLeviProduct π) LinearMap.id
  obtain ⟨p', hp'⟩ := LinearMap.exists_extend (p := kFiniteLeviProduct π') LinearMap.id
  let r := E.symm.toLinearMap.comp p
  let r' := E'.symm.toLinearMap.comp p'
  have hret (v : kFiniteLeviProduct π) : r v = E.symm v :=
    congrArg E.symm (LinearMap.congr_fun hp v)
  have hret' (w : kFiniteLeviProduct π') : r' w = E'.symm w :=
    congrArg E'.symm (LinearMap.congr_fun hp' w)
  have hv (v : ⨂[ℂ] i, (π i).KFinite) : r (E v) = v := (hret (E v)).trans (E.symm_apply_apply v)
  have hw (w : ⨂[ℂ] i, (π' i).KFinite) : r' (E' w) = w :=
    (hret' (E' w)).trans (E'.symm_apply_apply w)
  refine ⟨((tensorPairing Q).compl₂ r').comp r, ?_, ?_, ?_⟩
  · intro v w
    change tensorPairing Q (r (kFiniteProduct π v)) (r' (kFiniteProduct π' w)) = _
    rw [← kFiniteTensorEquiv_tprod π v, ← kFiniteTensorEquiv_tprod π' w]
    rw [hv, hw, tensorPairing_tprod]
  · intro v h
    apply E.symm.injective
    rw [map_zero, ← hret]
    apply (injective_iff_map_eq_zero _).mp (tensorPairing_left Q hL)
    apply LinearMap.ext
    intro w
    specialize h (E' w)
    change tensorPairing Q (r v) (r' (E' w)) = 0 at h
    rw [hw] at h
    simpa only [LinearMap.zero_apply] using h
  · intro w h
    apply E'.symm.injective
    rw [map_zero, ← hret']
    apply tensorPairing_right Q hR
    intro v
    specialize h (E v)
    change tensorPairing Q (r (E v)) (r' w) = 0 at h
    rwa [hv] at h

end Langlands.NormalizedIntertwining.Archimedean
