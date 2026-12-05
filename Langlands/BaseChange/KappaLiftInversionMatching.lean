import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.BaseChange.AuxiliaryWeylIntegral
import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatchingReduction
import Langlands.BaseChange.CyclicNormDeterminant

/-!
# Matching orbital integrals under inversion

For the cyclic automorphic induction of Henniart–Herb, inversion `γ ↦ γ⁻¹` preserves matching
of orbital integrals up to a sign: if `φ` on `GL_{md}(F)` and `f` on `GL_m(E)` have matching
orbital integrals (`AreKappaMatching`), then so do `g ↦ φ(g⁻¹)` and `h ↦ ε f(h⁻¹)`, where
`ε = κ(inversionSignUnit F d m)` and `inversionSignUnit F d m = (−1)^{m² · d(d−1)/2}`, written as
a product over the pairs `i < j` in `Fin d`.

The ingredients are:

* the characteristic polynomial of `A⁻¹` has the inverse roots of that of `A`, so
  `r(A⁻¹, B⁻¹) = (−1)^{m²} r(A, B) / (det A det B)^m` (`charpolyResultant_inv`);
* hence `Δ̃(γ⁻¹) = (−1)^{m² d(d−1)/2} Δ̃(γ) N_{E/F}(det γ)^{−m(d−1)}`, and since `κ` is trivial
  on norms, `Δ^{H,2}_G(γ⁻¹) = ε Δ^{H,2}_G(γ)`;
* `D(γ⁻¹) = D(γ)` for the Weyl discriminant, so `Δ^{H,1}_G(γ⁻¹) = Δ^{H,1}_G(γ)`;
* `γ` and `γ⁻¹` have the same centralizer, and the orbital integral of `φ` at `γ⁻¹` is the
  orbital integral of `g ↦ φ(g⁻¹)` at `γ`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure _root_.Polynomial
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands
open Langlands.BaseChange.AuxiliaryTransfer (adMat weylDiscriminantRing weylDiscriminant_eq_ring)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w

section PolynomialInverse

variable {L : Type w} [Field L] {m : ℕ}

theorem reverse_one_eq : (1 : L[X]).reverse = 1 := by
  rw [← C_1, reverse_C]

theorem reverse_multiset_prod_of_field (s : Multiset L[X]) :
    s.prod.reverse = (s.map reverse).prod := by
  induction s using Multiset.induction with
  | empty => simpa using reverse_one_eq
  | cons p s ih =>
    rw [Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons, Multiset.prod_cons]

theorem reverse_X_sub_C_eq (a : L) : (X - C a).reverse = 1 - C a * X := by
  have hX : (X : L[X]).reverse = 1 := by simpa [reverse_one_eq] using reverse_mul_X (1 : L[X])
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X, pow_one, C_neg]
  ring

/-- Over a field where the characteristic polynomial of the invertible matrix `A` splits, the
characteristic polynomial of `A⁻¹` is `∏ (X − a⁻¹)` over the roots `a` of that of `A`. -/
theorem charpoly_inv_eq_prod_of_splits (A : Matrix (Fin m) (Fin m) L) (hA : IsUnit A)
    (hs : A.charpoly.Splits) :
    (A⁻¹).charpoly = (A.charpoly.roots.map fun a => X - C a⁻¹).prod := by
  set f := A.charpoly with hf
  have hmon : f.Monic := Matrix.charpoly_monic A
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hroot : ∀ a ∈ f.roots, a ≠ 0 := by
    intro a ha h0
    rw [h0] at ha
    have h1 := (mem_roots hmon.ne_zero).mp ha
    rw [IsRoot, ← coeff_zero_eq_eval_zero] at h1
    exact hdet (by rw [Matrix.det_eq_sign_charpoly_coeff, ← hf, h1, mul_zero])
  set P := (f.roots.map fun a => X - C a⁻¹).prod with hP
  have hPmon : P.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  have hrev : f.reverse = C ((f.roots.map fun a => -a).prod) * P := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hmon]
    rw [reverse_multiset_prod_of_field, Multiset.map_map, map_multiset_prod C, Multiset.map_map,
      hP, ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => ?_)
    simp only [Function.comp_apply, reverse_X_sub_C_eq, C_neg]
    have h1 : C a * C a⁻¹ = (1 : L[X]) := by rw [← C_mul, mul_inv_cancel₀ (hroot a ha), C_1]
    linear_combination (-1 : L[X]) * h1
  set c : L := (-1) ^ m * A.det⁻¹ * (f.roots.map fun a => -a).prod with hc
  have hcP : (A⁻¹).charpoly = C c * P := by
    rw [Matrix.charpoly_inv _ hA, ← Matrix.reverse_charpoly, ← hf, hrev, Ring.inverse_eq_inv',
      Fintype.card_fin, hc, C_mul, C_mul, C_pow, C_neg, C_1]
    ring
  have hc1 : c = 1 := by
    have h1 := (Matrix.charpoly_monic A⁻¹).leadingCoeff
    rw [hcP, leadingCoeff_mul, leadingCoeff_C, hPmon.leadingCoeff, mul_one] at h1
    exact h1
  rw [hcP, hc1, C_1, one_mul]

theorem roots_charpoly_inv_of_splits (A : Matrix (Fin m) (Fin m) L) (hA : IsUnit A)
    (hs : A.charpoly.Splits) :
    (A⁻¹).charpoly.roots = A.charpoly.roots.map fun a => a⁻¹ := by
  rw [charpoly_inv_eq_prod_of_splits A hA hs]
  have : (A.charpoly.roots.map fun a => X - C a⁻¹) =
      ((A.charpoly.roots.map fun a => a⁻¹).map fun a => X - C a) := by
    rw [Multiset.map_map]; rfl
  rw [this, roots_multiset_prod_X_sub_C]

theorem prod_roots_charpoly_of_splits (A : Matrix (Fin m) (Fin m) L) (hs : A.charpoly.Splits) :
    A.charpoly.roots.prod = A.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, hs.coeff_zero_eq_prod_roots_of_monic (Matrix.charpoly_monic A),
    Matrix.charpoly_natDegree_eq_dim, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

theorem card_roots_charpoly_of_splits (A : Matrix (Fin m) (Fin m) L) (hs : A.charpoly.Splits) :
    Multiset.card A.charpoly.roots = m := by
  rw [← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem roots_charpoly_ne_zero (A : Matrix (Fin m) (Fin m) L) (hA : IsUnit A) :
    ∀ a ∈ A.charpoly.roots, a ≠ 0 := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  intro a ha h0
  rw [h0] at ha
  have h1 := (mem_roots (Matrix.charpoly_monic A).ne_zero).mp ha
  rw [IsRoot, ← coeff_zero_eq_eval_zero] at h1
  exact hdet (by rw [Matrix.det_eq_sign_charpoly_coeff, h1, mul_zero])

/-- Over an algebraically closed field: `r(A⁻¹, B⁻¹) = (−1)^{m²} r(A, B) / (det A det B)^m` for
the resultant of the characteristic polynomials. -/
theorem resultant_charpoly_inv_of_isAlgClosed [IsAlgClosed L] (A B : Matrix (Fin m) (Fin m) L)
    (hA : IsUnit A) (hB : IsUnit B) :
    resultant (A⁻¹).charpoly (B⁻¹).charpoly m m =
      (-1) ^ (m * m) * resultant A.charpoly B.charpoly m m * ((A.det * B.det) ^ m)⁻¹ := by
  have hsA := IsAlgClosed.splits A.charpoly
  have hsB := IsAlgClosed.splits B.charpoly
  have hsA' := IsAlgClosed.splits (A⁻¹).charpoly
  have hsB' := IsAlgClosed.splits (B⁻¹).charpoly
  have hdeg (M : Matrix (Fin m) (Fin m) L) : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hres (M N : Matrix (Fin m) (Fin m) L) (hM : M.charpoly.Splits) (hN : N.charpoly.Splits) :
      resultant M.charpoly N.charpoly m m =
        ((M.charpoly.roots ×ˢ N.charpoly.roots).map fun ij => ij.1 - ij.2).prod := by
    have := resultant_eq_prod_roots_sub M.charpoly N.charpoly (Matrix.charpoly_monic M)
      (Matrix.charpoly_monic N) hM hN
    rwa [hdeg M, hdeg N] at this
  rw [hres _ _ hsA' hsB', hres _ _ hsA hsB, roots_charpoly_inv_of_splits A hA hsA,
    roots_charpoly_inv_of_splits B hB hsB, Multiset.prod_map_product_eq_prod_prod,
    Multiset.prod_map_product_eq_prod_prod, ← prod_roots_charpoly_of_splits A hsA,
    ← prod_roots_charpoly_of_splits B hsB]
  have hA0 := roots_charpoly_ne_zero A hA
  have hB0 := roots_charpoly_ne_zero B hB
  have hcA := card_roots_charpoly_of_splits A hsA
  have hcB := card_roots_charpoly_of_splits B hsB
  set RA := A.charpoly.roots
  set RB := B.charpoly.roots
  have hinner : ∀ a ∈ RA, (RB.map fun b => a⁻¹ - b⁻¹).prod =
      (-1) ^ m * (RB.map fun b => a - b).prod * ((a ^ m)⁻¹ * RB.prod⁻¹) := by
    intro a ha
    have : (RB.map fun b => a⁻¹ - b⁻¹) =
        RB.map fun b => (-1) * (a - b) * (a⁻¹ * b⁻¹) := by
      refine Multiset.map_congr rfl fun b hb => ?_
      field_simp [hA0 a ha, hB0 b hb]
      ring
    rw [this]
    simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      Multiset.prod_map_inv', hcB, inv_pow]
  simp only [Multiset.map_map, Function.comp_def]
  rw [Multiset.map_congr rfl hinner]
  simp only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    Multiset.prod_map_inv, Multiset.prod_map_pow, Multiset.map_id', hcA]
  ring

end PolynomialInverse

section ResultantInverse

variable {K : Type w} [Field K] {m : ℕ}

/-- `r(γ⁻¹, δ⁻¹) = (−1)^{m²} r(γ, δ) / (det γ det δ)^m` for `γ, δ ∈ GL_m(K)`. -/
theorem charpolyResultant_inv (γ δ : GeneralLinear m K) :
    charpolyResultant γ⁻¹ δ⁻¹ =
      (-1) ^ (m * m) * charpolyResultant γ δ *
        (((γ : Matrix (Fin m) (Fin m) K).det * (δ : Matrix (Fin m) (Fin m) K).det) ^ m)⁻¹ := by
  let Lc := AlgebraicClosure K
  let φ : K →+* Lc := algebraMap K Lc
  let ι : GeneralLinear m K →* GeneralLinear m Lc := Units.map φ.mapMatrix.toMonoidHom
  have hdeg (M : Matrix (Fin m) (Fin m) K) : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmap (x : GeneralLinear m K) :
      (x : Matrix (Fin m) (Fin m) K).charpoly.map φ = ((ι x : GeneralLinear m Lc) :
        Matrix (Fin m) (Fin m) Lc).charpoly :=
    (Matrix.charpoly_map _ φ).symm
  have hmapinv (x : GeneralLinear m K) :
      ((x⁻¹ : GeneralLinear m K) : Matrix (Fin m) (Fin m) K).charpoly.map φ =
        ((ι x : GeneralLinear m Lc) : Matrix (Fin m) (Fin m) Lc)⁻¹.charpoly := by
    rw [hmap, map_inv, Matrix.coe_units_inv]
  have hdet (x : GeneralLinear m K) :
      φ (x : Matrix (Fin m) (Fin m) K).det = ((ι x : GeneralLinear m Lc) :
        Matrix (Fin m) (Fin m) Lc).det :=
    φ.map_det _
  apply φ.injective
  unfold charpolyResultant
  simp only [map_mul, map_inv₀, map_pow, map_neg, map_one, hdet]
  rw [← resultant_map_map, ← resultant_map_map, hmapinv, hmapinv, hmap, hmap]
  simp only [hdeg]
  exact resultant_charpoly_inv_of_isAlgClosed _ _ (Units.isUnit _) (Units.isUnit _)

end ResultantInverse

section PairProduct

/-- For `a : Fin d → M`, `(∏_{i<j} a_i) (∏_{i<j} a_j) = ∏_i a_i^{d−1}`, that is,
`∏_{i<j} a_i a_j = ∏_i a_i^{d−1}`. -/
theorem prod_Ioi_mul_eq_prod_pow {M : Type w} [CommMonoid M] {d : ℕ} (a : Fin d → M) :
    (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, a i) * (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, a j) =
      ∏ i : Fin d, a i ^ (d - 1) := by
  have hswap : ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, a j = ∏ j : Fin d, ∏ _i ∈ Finset.Iio j, a j :=
    Finset.prod_comm' (fun i j => by simp [Finset.mem_Ioi, Finset.mem_Iio])
  rw [hswap]
  simp only [Finset.prod_const]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Fin.card_Ioi, Fin.card_Iio]
  congr 1
  have := i.isLt
  omega

end PairProduct

section TransferFactorInverse

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d m : ℕ}
  {σ : E ≃ₐ[F] E}

/-- The sign `∏_{0 ≤ i < j ≤ d−1} (−1)^{m²} = (−1)^{m² d(d−1)/2}` in `F^×`, by which the transfer
factor of cyclic induction changes under `γ ↦ γ⁻¹`. -/
def inversionSignUnit (F : Type u) [Field F] (d m : ℕ) : Fˣ :=
  ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (-1 : Fˣ) ^ (m * m)

theorem inversionSignUnit_mul_self (F : Type u) [Field F] (d m : ℕ) :
    inversionSignUnit F d m * inversionSignUnit F d m = 1 := by
  simp only [inversionSignUnit, ← Finset.prod_mul_distrib, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, Finset.prod_const_one]

theorem algebraMap_inversionSignUnit (d m : ℕ) :
    algebraMap F E (inversionSignUnit F d m : F) =
      ∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (-1 : E) ^ (m * m) := by
  simp [inversionSignUnit, Units.coe_prod, map_prod]

/-- `Δ̃(γ⁻¹) = ∏_{i<j} (−1)^{m²} · Δ̃(γ) · N_{E/F}(det γ)^{−(d−1)m}`. -/
theorem cyclicResultantProduct_inv (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E) :
    cyclicResultantProduct σ d γ⁻¹ =
      (∏ i : Fin d, ∏ _j ∈ Finset.Ioi i, (-1 : E) ^ (m * m)) * cyclicResultantProduct σ d γ *
        ((algebraMap F E (Algebra.norm F (γ : Matrix (Fin m) (Fin m) E).det)) ^
          ((d - 1) * m))⁻¹ := by
  have hdet (i : ℕ) : ((entrywiseAut (σ ^ i) m γ : GeneralLinear m E) :
      Matrix (Fin m) (Fin m) E).det = (σ ^ i) (γ : Matrix (Fin m) (Fin m) E).det := by
    change (Matrix.map (γ : Matrix (Fin m) (Fin m) E)
      ((σ ^ i : E ≃ₐ[F] E) : E →+* E)).det = _
    exact (((σ ^ i : E ≃ₐ[F] E) : E →+* E).map_det _).symm
  unfold cyclicResultantProduct
  simp only [map_inv, charpolyResultant_inv, hdet, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Finset.prod_pow]
  simp only [prod_Ioi_mul_eq_prod_pow (fun i : Fin d => (σ ^ (i : ℕ)) (γ : Matrix (Fin m) (Fin m) E).det)]
  rw [Finset.prod_pow, prod_pow_apply_eq_norm hσ, ← pow_mul]

private theorem transferFactorTwo_of_algebraMap {κ : Fˣ →* Circle} {e₀ : E}
    {γ : GeneralLinear m E} {a : Fˣ}
    (ha : algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ) :
    inductionTransferFactorTwo κ σ d e₀ γ = ((κ a : Circle) : ℂ) := by
  have hex : ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ := ⟨a, ha⟩
  rw [inductionTransferFactorTwo, dite_eq_left hex]
  have : hex.choose = a := Units.ext ((algebraMap F E).injective (hex.choose_spec.trans ha.symm))
  rw [this]

private theorem transferFactorTwo_of_not_exists {κ : Fˣ →* Circle} {e₀ : E}
    {γ : GeneralLinear m E}
    (h : ¬ ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ) :
    inductionTransferFactorTwo κ σ d e₀ γ = 0 := by
  rw [inductionTransferFactorTwo, dite_eq_right h]

variable [FiniteDimensional F E]

/-- `Δ^{H,2}_G(γ⁻¹) = κ(ε) Δ^{H,2}_G(γ)` with `ε = inversionSignUnit F d m`, for a character `κ`
trivial on the norms from `E`. -/
theorem inductionTransferFactorTwo_inv (hσ : IsCyclicAlgebra σ d) (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) (e₀ : E) (γ : GeneralLinear m E) :
    inductionTransferFactorTwo κ σ d e₀ γ⁻¹ =
      ((κ (inversionSignUnit F d m) : Circle) : ℂ) * inductionTransferFactorTwo κ σ d e₀ γ := by
  have hdet0 : (γ : Matrix (Fin m) (Fin m) E).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp γ.isUnit).ne_zero
  let N : Fˣ := LocalClassField.normUnits F E (Units.mk0 _ hdet0)
  let u : Fˣ := inversionSignUnit F d m * (N ^ ((d - 1) * m))⁻¹
  have hval : (u : F) = (inversionSignUnit F d m : F) *
      ((Algebra.norm F (γ : Matrix (Fin m) (Fin m) E).det) ^ ((d - 1) * m))⁻¹ := by
    simp [u, N, LocalClassField.normUnits]
  have hu : algebraMap F E (u : F) * (e₀ * cyclicResultantProduct σ d γ) =
      e₀ * cyclicResultantProduct σ d γ⁻¹ := by
    rw [hval, map_mul, algebraMap_inversionSignUnit, map_inv₀, map_pow,
      cyclicResultantProduct_inv hσ γ]
    ring
  have hκN : κ N = 1 := by
    rw [← MonoidHom.mem_ker, hκ]
    exact ⟨_, rfl⟩
  have hκu : κ u = κ (inversionSignUnit F d m) := by
    simp only [u, map_mul, map_inv, map_pow, hκN, one_pow, inv_one, mul_one]
  by_cases h : ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ
  · obtain ⟨a, ha⟩ := h
    have ha' : algebraMap F E ((u * a : Fˣ) : F) = e₀ * cyclicResultantProduct σ d γ⁻¹ := by
      rw [Units.val_mul, map_mul, ha, hu]
    rw [transferFactorTwo_of_algebraMap ha', transferFactorTwo_of_algebraMap ha, map_mul, hκu,
      Circle.coe_mul]
  · have h' : ¬ ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ⁻¹ := by
      rintro ⟨a', ha'⟩
      refine h ⟨u⁻¹ * a', ?_⟩
      rw [Units.val_mul, map_mul, ha', ← hu, ← mul_assoc, ← map_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, map_one, one_mul]
    rw [transferFactorTwo_of_not_exists h', transferFactorTwo_of_not_exists h, mul_zero]

end TransferFactorInverse

section WeylInverse

theorem adMat_inv_eq_reindex_transpose {R : Type w} [CommRing R] {n : ℕ}
    (X : Matrix.GeneralLinearGroup (Fin n) R) :
    adMat X⁻¹ = Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (adMat X).transpose := by
  ext p q
  simp only [adMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.of_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    inv_inv, Prod.swap_inj]
  rw [mul_comm]
  by_cases h : p = q
  · subst h; simp
  · simp [h, Ne.symm h]

theorem weylDiscriminantRing_inv {R : Type w} [CommRing R] {n : ℕ}
    (X : Matrix.GeneralLinearGroup (Fin n) R) :
    weylDiscriminantRing X⁻¹ = weylDiscriminantRing X := by
  rw [weylDiscriminantRing, weylDiscriminantRing, adMat_inv_eq_reindex_transpose,
    Matrix.charpoly_reindex, Matrix.charpoly_transpose]

/-- The Weyl discriminant is invariant under inversion: `D(γ⁻¹) = D(γ)`. -/
theorem weylDiscriminant_inv_eq {K : Type w} [Field K] {n : ℕ} (γ : GeneralLinear n K) :
    weylDiscriminant γ⁻¹ = weylDiscriminant γ := by
  rw [weylDiscriminant_eq_ring, weylDiscriminant_eq_ring, weylDiscriminantRing_inv]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] {d m : ℕ}

theorem inductionTransferFactorOne_inv (b : Module.Basis (Fin d) F E) (γ : GeneralLinear m E) :
    inductionTransferFactorOne b γ⁻¹ = inductionTransferFactorOne b γ := by
  simp only [inductionTransferFactorOne, map_inv, weylDiscriminant_inv_eq]

/-- `Δ^H_G(γ⁻¹) = κ(ε) Δ^H_G(γ)` with `ε = inversionSignUnit F d m`. -/
theorem inductionTransferFactor_inv [FiniteDimensional F E] {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) (e₀ : E) (γ : GeneralLinear m E) :
    inductionTransferFactor b κ σ e₀ γ⁻¹ =
      ((κ (inversionSignUnit F d m) : Circle) : ℂ) * inductionTransferFactor b κ σ e₀ γ := by
  rw [inductionTransferFactor, inductionTransferFactor, inductionTransferFactorOne_inv,
    inductionTransferFactorTwo_inv hσ κ hκ]
  ring

end WeylInverse

section OrbitalInverse

variable {K : Type w} [Field K] {n : ℕ}

/-- `γ` and `γ⁻¹` have the same centralizer. -/
theorem glCentralizer_eq_of_eq_inv {x y : GeneralLinear n K} (hy : y = x⁻¹) :
    glCentralizer x = glCentralizer y := by
  subst hy
  ext c
  rw [mem_twistedCentralizer, mem_twistedCentralizer, MonoidHom.id_apply,
    show c⁻¹ * x⁻¹ * c = (c⁻¹ * x * c)⁻¹ by group, inv_inj]

variable [TopologicalSpace K]

/-- The orbital integral at `γ⁻¹` is the orbital integral at `γ` of `g ↦ f(g⁻¹)`, for the same
measure on the common orbit space. -/
theorem orbitalIntegral_inv {x y : GeneralLinear n K} (hy : y = x⁻¹)
    (h : glCentralizer x = glCentralizer y) (ν : Measure (LeftQuotient (glCentralizer x)))
    (f : GeneralLinear n K → ℂ) :
    orbitalIntegral y (Measure.map (leftQuotientEquivOfEq h) ν) f =
      orbitalIntegral x ν (fun g => f g⁻¹) := by
  subst hy
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [show Measure.map (leftQuotientEquivOfEq h) ν =
      Measure.map (leftQuotientEquivOfEq h).toMeasurableEquiv ν from rfl, integral_map_equiv]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h a =>
    change f (a⁻¹ * x⁻¹ * a) = f ((a⁻¹ * x * a)⁻¹)
    congr 1
    group

theorem orbitalIntegral_const_mul_left (γ : GeneralLinear n K)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (c : ℂ) (f : GeneralLinear n K → ℂ) :
    orbitalIntegral γ ν (fun g => c * f g) = c * orbitalIntegral γ ν f := by
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h a => rfl

/-- The `κ`-orbital integral at `γ⁻¹` is the `κ`-orbital integral at `γ` of `g ↦ φ(g⁻¹)`. -/
theorem kappaOrbitalIntegral_inv (κ : Kˣ →* Circle) {x y : GeneralLinear n K} (hy : y = x⁻¹)
    (h : glCentralizer x = glCentralizer y) (ν : Measure (LeftQuotient (glCentralizer x)))
    (φ : GeneralLinear n K → ℂ) :
    kappaOrbitalIntegral κ y (Measure.map (leftQuotientEquivOfEq h) ν) φ =
      kappaOrbitalIntegral κ x ν (fun g => φ g⁻¹) := by
  subst hy
  unfold kappaOrbitalIntegral
  by_cases hc : ∀ c ∈ glCentralizer x, (κ.comp GeneralLinear.determinant) c = 1
  · have hc' : ∀ c ∈ glCentralizer x⁻¹, (κ.comp GeneralLinear.determinant) c = 1 :=
      fun c hcm => hc c (by rw [h]; exact hcm)
    rw [dite_eq_left hc', dite_eq_left hc]
    unfold weightedOrbitalIntegral
    rw [show Measure.map (leftQuotientEquivOfEq h) ν =
        Measure.map (leftQuotientEquivOfEq h).toMeasurableEquiv ν from rfl, integral_map_equiv]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      change ((κ.comp GeneralLinear.determinant a : Circle) : ℂ) * φ (a⁻¹ * x⁻¹ * a) =
        ((κ.comp GeneralLinear.determinant a : Circle) : ℂ) * φ ((a⁻¹ * x * a)⁻¹)
      congr 2
      group
  · have hc' : ¬ ∀ c ∈ glCentralizer x⁻¹, (κ.comp GeneralLinear.determinant) c = 1 :=
      fun hc' => hc fun c hcm => hc' c (by rw [← h]; exact hcm)
    rw [dite_eq_right hc', dite_eq_right hc]

end OrbitalInverse

section Matching

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
variable {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E] [TopologicalSpace E]
  [IsTopologicalRing E] {d m : ℕ} {σ₀ : E ≃ₐ[F] E}
variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
variable [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

/-- Matching is preserved by inversion up to the sign `κ(ε)`: if `φ` and `f` have matching
orbital integrals, so do `g ↦ φ(g⁻¹)` and `h ↦ κ(ε) f(h⁻¹)`, with `ε = inversionSignUnit F d m`. -/
theorem AreKappaMatching.inversion (hσ : IsCyclicAlgebra σ₀ d) (b : Module.Basis (Fin d) F E)
    (hι : Continuous (restrictionEmbedding b m)) (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) (e₀ : E)
    {μG : Measure (GeneralLinear (m * d) F)} {μH : Measure (GeneralLinear m E)}
    {φ φ' : GeneralLinear (m * d) F → ℂ} {f f' : GeneralLinear m E → ℂ}
    (h : AreKappaMatching b κ σ₀ e₀ μG μH φ f) (hφ' : ∀ g, φ' g = φ g⁻¹)
    (hf' : ∀ g, f' g = ((κ (inversionSignUnit F d m) : Circle) : ℂ) * f g⁻¹) :
    AreKappaMatching b κ σ₀ e₀ μG μH φ' f' := by
  have hφeq : φ' = fun g => φ g⁻¹ := funext hφ'
  have hfeq : f' = fun g => ((κ (inversionSignUnit F d m) : Circle) : ℂ) * f g⁻¹ := funext hf'
  subst hφeq hfeq
  intro γ hγ μTH _ _ μTG _ _ νH νG hcH hcG hmeas
  have hε2 : ((κ (inversionSignUnit F d m) : Circle) : ℂ) *
      ((κ (inversionSignUnit F d m) : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← map_mul, inversionSignUnit_mul_self, map_one, Circle.coe_one]
  have hH : glCentralizer γ = glCentralizer γ⁻¹ := glCentralizer_eq_of_eq_inv rfl
  have hG : glCentralizer (restrictionEmbedding b m γ) =
      glCentralizer (restrictionEmbedding b m γ⁻¹) :=
    glCentralizer_eq_of_eq_inv (map_inv _ _)
  let := isMulRightInvariant_map (subgroupContinuousMulEquivOfEq hH) μTH
  have : (Measure.map (subgroupContinuousMulEquivOfEq hH) μTH).IsHaarMeasure :=
    (subgroupContinuousMulEquivOfEq hH).isHaarMeasure_map μTH
  let := isMulRightInvariant_map (subgroupContinuousMulEquivOfEq hG) μTG
  have : (Measure.map (subgroupContinuousMulEquivOfEq hG) μTG).IsHaarMeasure :=
    (subgroupContinuousMulEquivOfEq hG).isHaarMeasure_map μTG
  have hcH' := isCompatible_of_eq hH μH μTH νH hcH
  have hcG' := isCompatible_of_eq hG μG μTG νG hcG
  have hm1 : Measurable (fun t : glCentralizer γ⁻¹ =>
      restrictionEmbedding b m (t : GeneralLinear m E)) :=
    (hι.comp continuous_subtype_val).measurable
  have hm2 : Measurable (fun t : glCentralizer (restrictionEmbedding b m γ⁻¹) =>
      (t : GeneralLinear (m * d) F)) :=
    continuous_subtype_val.measurable
  have he1 : Measurable (subgroupContinuousMulEquivOfEq hH :
      glCentralizer γ → glCentralizer γ⁻¹) :=
    (subgroupContinuousMulEquivOfEq hH).continuous.measurable
  have he2 : Measurable (subgroupContinuousMulEquivOfEq hG :
      glCentralizer (restrictionEmbedding b m γ) →
        glCentralizer (restrictionEmbedding b m γ⁻¹)) :=
    (subgroupContinuousMulEquivOfEq hG).continuous.measurable
  have hmeas' : Measure.map (fun t : glCentralizer γ⁻¹ =>
        restrictionEmbedding b m (t : GeneralLinear m E))
        (Measure.map (subgroupContinuousMulEquivOfEq hH) μTH) =
      Measure.map (fun t : glCentralizer (restrictionEmbedding b m γ⁻¹) =>
        (t : GeneralLinear (m * d) F))
        (Measure.map (subgroupContinuousMulEquivOfEq hG) μTG) := by
    rw [Measure.map_map hm1 he1, Measure.map_map hm2 he2]
    exact hmeas
  have hreg : IsRegularSemisimple (restrictionEmbedding b m γ⁻¹) := by
    rw [map_inv]
    exact isRegularSemisimple_inv hγ
  have key := h γ⁻¹ hreg _ _ _ _ hcH' hcG' hmeas'
  rw [kappaOrbitalIntegral_inv κ (map_inv _ _) hG νG φ, orbitalIntegral_inv rfl hH νH f,
    inductionTransferFactor_inv hσ b κ hκ e₀ γ] at key
  rw [orbitalIntegral_const_mul_left, ← key, ← mul_assoc, ← mul_assoc, hε2, one_mul]

end Matching

end Langlands.BaseChange
