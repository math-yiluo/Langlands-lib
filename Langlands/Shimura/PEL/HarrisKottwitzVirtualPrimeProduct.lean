import Langlands.Shimura.Unitary.KottwitzGeometricDescent
import Langlands.AbelianVariety.FiniteField.HarrisPrimeCardProof
import Mathlib.FieldTheory.Galois.Infinite

/-! # Products of evaluations at a prime of a number field -/

open NumberField IsDedekindDomain Langlands.Global
open scoped Classical TensorProduct

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal KottwitzLocal.GeometricChart KottwitzDual

variable {M : Type} [Field M] [NumberField M] {p : ℕ} [Fact p.Prime]
    (θ : ℂ →+* PadicAlgCl p) (w : HeightOneSpectrum (𝓞 M))
    {J : Type} [Field J] [CharZero J]

private def primeEval (e : J →ₐ[ℚ] PadicAlgCl p) (i : M →+* ℂ) :
    J ⊗[ℚ] M →ₐ[ℚ] PadicAlgCl p :=
  Algebra.TensorProduct.lift e (θ.comp i).toRatAlgHom (fun _ _ => Commute.all _ _)

/-- The factor of the geometric norm indexed by embeddings inducing `w`. -/
def primeProduct (e : J →ₐ[ℚ] PadicAlgCl p) : J ⊗[ℚ] M →* PadicAlgCl p :=
  ∏ i : {i : M →+* ℂ // harrisPrime p θ i = w}, (primeEval θ e i.val).toMonoidHom

variable [IsTotallyComplex M]

theorem primeProduct_galois (e : J →ₐ[ℚ] PadicAlgCl p)
    (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : J ⊗[ℚ] M) :
    γ (primeProduct θ w e x) =
      primeProduct θ w ((γ.restrictScalars ℚ).toAlgHom.comp e) x := by
  let τ := galoisCMEmbeddingPerm (K := M) (θ := θ) γ
  have ht (i : M →+* ℂ) : harrisPrime p θ (τ i) = harrisPrime p θ i := by
    apply HeightOneSpectrum.ext
    ext z
    unfold τ
    rw [harrisPrime_asIdeal, harrisPrime_asIdeal, mem_embeddingIdeal, mem_embeddingIdeal,
      harrisValuation_apply, harrisValuation_apply, theta_galoisCMEmbeddingPerm_apply,
      padicAlgCl_valuation_algEquiv]
  let t := τ.subtypeEquiv (p := fun i => harrisPrime p θ i = w)
    (q := fun i => harrisPrime p θ i = w) (fun i => by rw [ht])
  rw [primeProduct, primeProduct, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply,
    map_prod]
  refine Fintype.prod_equiv t _ _ ?_
  intro i
  change γ (primeEval θ e i.val x) = primeEval θ _ (τ i.val) x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul j m =>
    change γ (e j * θ (i.val m)) = γ (e j) * θ (τ i.val m)
    unfold τ
    rw [map_mul, theta_galoisCMEmbeddingPerm_apply]

variable {r : ℕ} (U : FrobeniusExtension.{0} p r)

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

theorem primeProduct_mem_range (x : U.field.Carrier ⊗[ℚ] M) :
    primeProduct θ w (U.embedding.restrictScalars ℚ) x ∈ Set.range U.embedding := by
  let := U.embedding.toAlgebra
  let : IsScalarTower ℚ_[p] U.field.Carrier (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' U.embedding.comp_algebraMap.symm
  let : IsGalois ℚ_[p] (PadicAlgCl p) := ⟨⟩
  let : IsGalois U.field.Carrier (PadicAlgCl p) := IsGalois.tower_top_of_isGalois ℚ_[p] _ _
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := U.field.Carrier)
    (K := PadicAlgCl p) _).mpr
  intro γ
  rw [show γ _ = _ from primeProduct_galois θ w (U.embedding.restrictScalars ℚ)
    (γ.restrictScalars ℚ_[p]) x]
  congr 2
  ext z
  exact γ.commutes z

theorem primeProduct_frobenius (x : U.field.Carrier ⊗[ℚ] M) (i : ℕ) :
    primeProduct θ w (U.embedding.restrictScalars ℚ)
      (AlgebraInvolution.changeCoefficients ((U.frobenius.restrictScalars ℚ) ^ i).toAlgHom x) =
    ((geometricFrobenius p).symm ^ i) (primeProduct θ w (U.embedding.restrictScalars ℚ) x) := by
  rw [primeProduct_galois]
  let σ := U.frobenius.restrictScalars ℚ
  have he (j : U.field.Carrier) : U.embedding ((σ ^ i) j) =
      ((geometricFrobenius p).symm ^ i) (U.embedding j) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        show U.embedding (σ _) = _ from U.arithmetic _, ih]
  rw [primeProduct, primeProduct, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  change primeEval θ _ k.val (AlgebraInvolution.changeCoefficients _ x) = primeEval θ _ k.val x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul j m => exact congrArg (· * θ (k.val m)) (he j)

/-- The valuation of the product on a cyclic norm is an `r`-th power of a
valuation in the unramified field. -/
theorem primeProduct_cyclic (g : M) (b : U.field.Carrier ⊗[ℚ] M)
    (hb : ((List.range r).map fun i => AlgebraInvolution.changeCoefficients
      ((U.frobenius.restrictScalars ℚ) ^ i).toAlgHom b).prod = (1 : U.field.Carrier) ⊗ₜ[ℚ] g) :
    ∃ z : U.field.Carrier, (PadicAlgCl.valued p).v
      (primeProduct θ w (U.embedding.restrictScalars ℚ) ((1 : U.field.Carrier) ⊗ₜ[ℚ] g)) =
      (PadicAlgCl.valued p).v (U.embedding z) ^ r := by
  obtain ⟨z, hz⟩ := primeProduct_mem_range θ w U b
  refine ⟨z, ?_⟩
  rw [← hb, map_list_prod, map_list_prod, List.map_map, List.map_map, hz]
  simp only [Function.comp_def, primeProduct_frobenius, padicAlgCl_valuation_algEquiv,
    List.map_const', List.length_range, List.prod_replicate]

end Langlands.Shimura.PEL.KottwitzPointCount
