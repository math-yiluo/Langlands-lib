import Langlands.Global.CompletionResidueAdic
import Mathlib.RingTheory.TensorProduct.Quotient
import Langlands.Global.AdelicFunctoriality.Norm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section

open NumberField IsDedekindDomain Function
open scoped NumberField

set_option autoImplicit false

namespace Langlands.Global.AdelicFunctoriality

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  (v : HeightOneSpectrum (𝓞 K))

private def abovePrimesEquiv : FinitePlacesAbove F v ≃ ↥(v.asIdeal.primesOver (𝓞 F)) where
  toFun w := ⟨w.val.asIdeal, w.val.isPrime, w.property⟩
  invFun I := ⟨⟨I.val, I.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot I.property⟩, I.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem map_eq_prod_of_unramified
    (h : ∀ w : FinitePlacesAbove F v, w.val.asIdeal.ramificationIdx (𝓞 K) = 1) :
    v.asIdeal.map (algebraMap (𝓞 K) (𝓞 F)) = ∏ w : FinitePlacesAbove F v, w.val.asIdeal := by
  classical
  rw [Ideal.map_algebraMap_eq_finsetProd_pow v.ne_bot, ← Finset.prod_set_coe]
  symm
  refine Fintype.prod_equiv (abovePrimesEquiv v) _ _ fun w => ?_
  change w.val.asIdeal = w.val.asIdeal ^ w.val.asIdeal.ramificationIdx (𝓞 K)
  rw [h w, pow_one]

variable (E : Type*) [Field E] [Algebra K E] [Algebra F E]
  [IsScalarTower K F E]

local notation "J" => FinitePlacesAbove F v
local notation "I" w:max => Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (HeightOneSpectrum.asIdeal (Subtype.val w))

omit [NumberField K] [Algebra K E] [IsScalarTower K F E] in
private theorem pairwise_extended_primes :
    Pairwise (IsCoprime on (fun w : J => I w)) := by
  intro w u h
  exact (w.val.isCoprime_of_ne u.val (mt Subtype.ext h)).map
    (Ideal.mapHom (algebraMap (𝓞 F) (𝓞 E)))

private theorem map_eq_iInf_of_unramified
    (h : ∀ w : J, w.val.asIdeal.ramificationIdx (𝓞 K) = 1) :
    v.asIdeal.map (algebraMap (𝓞 K) (𝓞 E)) = ⨅ w : J, I w := by
  classical
  rw [IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 F) (𝓞 E), ← Ideal.map_map,
    map_eq_prod_of_unramified v h]
  have he : (∏ w : J, I w) = ⨅ w : J, I w := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (fun a _ b _ hab => pairwise_extended_primes (F := F) v E hab)]
    simp
  exact (map_prod (Ideal.mapHom (algebraMap (𝓞 F) (𝓞 E)))
    (fun w : J => w.val.asIdeal) Finset.univ).trans he

/-- The Chinese remainder decomposition over primes of the intermediate field.
The top field may ramify over these primes. -/
def intermediateResidueEquiv (h : ∀ w : J, w.val.asIdeal.ramificationIdx (𝓞 K) = 1) :
    (𝓞 E ⧸ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 E))) ≃+* (∀ w : J, 𝓞 E ⧸ I w) :=
  (Ideal.quotEquivOfEq (map_eq_iInf_of_unramified v E h)).trans
    (Ideal.quotientInfRingEquivPiQuotient _ (pairwise_extended_primes v E))

@[simp] theorem intermediateResidueEquiv_mk
    (h : ∀ w : J, w.val.asIdeal.ramificationIdx (𝓞 K) = 1) (x : 𝓞 E) (w : J) :
    intermediateResidueEquiv v E h (Ideal.Quotient.mk _ x) w = Ideal.Quotient.mk _ x := rfl

open scoped TensorProduct
open CompletionResidue

local notation "R" => HeightOneSpectrum.adicCompletionIntegers K v
local notation "k" => IsLocalRing.ResidueField R
local notation "S" => R ⊗[𝓞 K] (𝓞 E)

private def adicResidueAlgEquiv : (𝓞 K ⧸ v.asIdeal) ≃ₐ[𝓞 K] k where
  __ := adicResidueEquiv K v
  commutes' x := by
    change adicResidueEquiv K v (Ideal.Quotient.mk _ x) = _
    rw [adicResidueEquiv_mk]
    rfl

/-- The special fibre of the completed coefficient tensor is the reduction of
the ring of integers modulo the extended prime. -/
def completedTensorResidueEquiv :
    (𝓞 E ⧸ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 E))) ≃+* (S ⊗[R] k) :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (𝓞 E) v.asIdeal).toRingEquiv.trans <|
    (Algebra.TensorProduct.congr (adicResidueAlgEquiv v)
      (AlgEquiv.refl : 𝓞 E ≃ₐ[𝓞 K] 𝓞 E)).toRingEquiv.trans <|
    (Algebra.TensorProduct.cancelBaseChange (𝓞 K) R k k (𝓞 E)).symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm R k S).toRingEquiv

@[simp] theorem completedTensorResidueEquiv_mk (x : 𝓞 E) :
    completedTensorResidueEquiv v E (Ideal.Quotient.mk _ x) =
      ((1 : R) ⊗ₜ[𝓞 K] x) ⊗ₜ[R] (1 : k) := by
  change (Algebra.TensorProduct.comm R k S)
    ((Algebra.TensorProduct.cancelBaseChange (𝓞 K) R k k (𝓞 E)).symm
      ((adicResidueAlgEquiv v 1) ⊗ₜ[𝓞 K] x)) = _
  rw [map_one]
  apply (Algebra.TensorProduct.comm R k S).symm.injective
  rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.comm_symm,
    Algebra.TensorProduct.comm_tmul]
  apply (Algebra.TensorProduct.cancelBaseChange (𝓞 K) R k k (𝓞 E)).injective
  rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]

end Langlands.Global.AdelicFunctoriality
