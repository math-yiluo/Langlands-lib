import Mathlib.RingTheory.TensorProduct.Pi

/-! # Tensoring a center decomposition with an algebra -/

noncomputable section

universe u

open scoped TensorProduct

namespace Langlands.CentralSimple.ProductEmbedding

variable {F E K : Type u} [Field F] [Field E] [Field K]
  [Algebra F E] [Algebra F K]
  {ι : Type u} {L : ι → Type u} [Fintype ι] [DecidableEq ι]
  [∀ i, Field (L i)] [∀ i, Algebra E (L i)]
variable (B : Type u) [Ring B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]

private def tensorTower : B ⊗[E] (E ⊗[F] K) ≃ₐ[E] B ⊗[F] K :=
  (Algebra.TensorProduct.assoc F E E B E K).symm.trans
    (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid E E B) (AlgEquiv.refl : K ≃ₐ[F] K))

private theorem tensorTower_symm_tmul (b : B) (k : K) :
    (tensorTower (F := F) (E := E) (K := K) B).symm (b ⊗ₜ[F] k) =
      b ⊗ₜ[E] ((1 : E) ⊗ₜ[F] k) := by
  simp [tensorTower, Algebra.TensorProduct.rid_symm_apply]

/-- A finite product decomposition of the extended center induces a product decomposition
of the scalar-extended algebra. -/
def tensorFactors (e : E ⊗[F] K ≃ₐ[E] ∀ i, L i) :
    K ⊗[F] B ≃+* ∀ i, L i ⊗[E] B :=
  (Algebra.TensorProduct.comm F K B).toRingEquiv.trans <|
  (tensorTower (F := F) (E := E) (K := K) B).symm.toRingEquiv.trans <|
  (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[E] B) e).toRingEquiv.trans <|
  (Algebra.TensorProduct.piRight E E B L).toRingEquiv.trans <|
  RingEquiv.piCongrRight fun i => (Algebra.TensorProduct.comm E B (L i)).toRingEquiv

/-- A pure tensor maps to the base-changed element in each field factor. -/
theorem tensorFactors_tmul (e : E ⊗[F] K ≃ₐ[E] ∀ i, L i) (k : K) (b : B) (i : ι) :
    tensorFactors B e (k ⊗ₜ[F] b) i = e ((1 : E) ⊗ₜ[F] k) i ⊗ₜ[E] b := by
  simp [tensorFactors, tensorTower_symm_tmul]

/-- On the scalar-extended center, the factor isomorphism is the componentwise
algebra map after the center decomposition. -/
theorem tensorFactors_center (e : E ⊗[F] K ≃ₐ[E] ∀ i, L i) (r : K ⊗[F] E) :
    tensorFactors B e
      (Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom F E B) r) =
    fun i => algebraMap (L i) (L i ⊗[E] B) (e (Algebra.TensorProduct.comm F K E r) i) := by
  induction r using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    ext i
    simp [TensorProduct.add_tmul]
  | tmul k s =>
    ext i
    rw [Algebra.TensorProduct.map_tmul, tensorFactors_tmul, Algebra.TensorProduct.comm_tmul]
    have hs : e (s ⊗ₜ[F] k) i = algebraMap E (L i) s * e ((1 : E) ⊗ₜ[F] k) i := by
      have hmul : (s ⊗ₜ[F] (1 : K)) * ((1 : E) ⊗ₜ[F] k) = s ⊗ₜ[F] k := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [← hmul, map_mul, Pi.mul_apply]
      change e (algebraMap E (E ⊗[F] K) s) i * _ = _
      rw [AlgEquiv.commutes, Pi.algebraMap_apply]
    rw [hs]
    change e ((1 : E) ⊗ₜ[F] k) i ⊗ₜ[E] (algebraMap E B s) =
      (algebraMap E (L i) s * e ((1 : E) ⊗ₜ[F] k) i) ⊗ₜ[E] (1 : B)
    rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

end Langlands.CentralSimple.ProductEmbedding
