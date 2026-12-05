import Langlands.BaseChange.CyclicInductionLeviTransferFactorStatement
import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.RelativeParabolicDiscriminantRegular
import Langlands.BaseChange.LeviClassSystem
import Langlands.BaseChange.CyclicInductionSpectrum
import Langlands.BaseChange.AuxiliaryTransferAlgebra
import Langlands.BaseChange.CyclicFieldNormProduct
import Langlands.BaseChange.CyclicInductionGaloisConjugacy

/-!
# Transfer factors of cyclic automorphic induction on a block Levi subgroup

Henniart–Lemaire, *Formules de caractères pour l'induction automorphe* (2010), 3.6 (printed
pp. 57–58), making precise Henniart–Herb (1995), §4.6, Lemma 1. This module proves
`CyclicInductionLeviTransferFactorStatement` (`cyclicInductionLeviTransferFactor`).

* `LeviTransferFactor.cyclicResultantProduct_leviEmbedding_eq`: multiplicativity of resultants
  writes `Δ̃` of a block diagonal element as the product of the `Δ̃` of its blocks, the sign
  `(-1)^{(Σ_{s<t} m_s m_t) d(d-1)/2}` and a norm from `E`.
* `LeviTransferFactor.inductionTransferFactorTwo_leviEmbedding`: the resulting comparison of
  the factors `κ(e Δ̃(γ))`.
* `LeviTransferFactor.restrictionEmbedding_leviEmbedding_eq`: the image in `GL_{md}(F)` of a
  block diagonal element is block diagonal for `scaledBlockShape B d`.
* `LeviTransferFactor.inductionTransferFactorOne_leviEmbedding`: the comparison of the positive
  factors, from the Weyl discriminant of a block diagonal element.

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands

universe u v

namespace LeviTransferFactor

/-! ### Products over pairs of indices -/

/-- A double product over `Fin n × Fin n` is the product of its diagonal terms and of the
products `f a b * f b a` over the pairs `a < b`. -/
theorem prod_prod_eq_diag_mul_pairs {n : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin n → Fin n → M) :
    ∏ a, ∏ b, f a b = (∏ a, f a a) * ∏ a, ∏ b ∈ Finset.Ioi a, (f a b * f b a) := by
  have hsplit (a : Fin n) :
      ∏ b, f a b = f a a * ((∏ b ∈ Finset.Ioi a, f a b) * ∏ b ∈ Finset.Iio a, f a b) := by
    have huniv : (Finset.univ : Finset (Fin n)) = insert a (Finset.Ioi a ∪ Finset.Iio a) := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio, true_iff]
      rcases lt_trichotomy b a with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hnot : a ∉ Finset.Ioi a ∪ Finset.Iio a := by simp
    have hdisj : Disjoint (Finset.Ioi a) (Finset.Iio a) := by
      rw [Finset.disjoint_left]
      intro b hb hb'
      exact lt_asymm (Finset.mem_Ioi.mp hb) (Finset.mem_Iio.mp hb')
    rw [huniv, Finset.prod_insert hnot, Finset.prod_union hdisj]
  have hswap : ∏ a, ∏ b ∈ Finset.Iio a, f a b = ∏ b, ∏ a ∈ Finset.Ioi b, f a b := by
    apply Finset.prod_comm'
    intro a b
    simp
  rw [Finset.prod_congr rfl fun a _ => hsplit a, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, hswap]
  simp only [Finset.prod_mul_distrib]

/-- Exchange of a product over the pairs `i < j` of `Fin d` with a product over a finset. -/
theorem prod_pairs_prod_comm {d : ℕ} {κ M : Type*} [CommMonoid M] (S : Finset κ)
    (g : κ → Fin d → Fin d → M) :
    ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ∏ s ∈ S, g s i j =
      ∏ s ∈ S, ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, g s i j := by
  calc ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ∏ s ∈ S, g s i j
      = ∏ i : Fin d, ∏ s ∈ S, ∏ j ∈ Finset.Ioi i, g s i j :=
        Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = ∏ s ∈ S, ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, g s i j := Finset.prod_comm

/-- The number of pairs `i < j` in `Fin d` is `d (d - 1) / 2`. -/
theorem sum_card_Ioi (d : ℕ) : ∑ i : Fin d, (Finset.Ioi i).card = d * (d - 1) / 2 := by
  have h : (∑ i : Fin d, (Finset.Ioi i).card) * 2 = d * (d - 1) := by
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i => d - 1 - i) d, ← Finset.sum_range_id_mul_two d]
    congr 1
    exact Finset.sum_range_reflect (fun i => i) d
  exact (Nat.div_eq_of_eq_mul_left (by norm_num) h.symm).symm

/-! ### Resultants of the blocks -/

section Resultant

open _root_.Polynomial
open scoped _root_.Polynomial

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]

variable {m : ℕ} (B : BlockShape m) (σ : E ≃ₐ[F] E) (γ : B.Levi E)

/-- The characteristic polynomial of the block `s` of `γ`, conjugated by `σ^i`. -/
def conjCharpoly (s : Fin B.length) (i : ℕ) : E[X] :=
  (γ s).val.charpoly.map (σ ^ i).toRingHom

/-- The resultant `r(σ^i γ_s, σ^j γ_t)` of the conjugated characteristic polynomials of the
blocks `s` and `t`. -/
def blockResultant (s t : Fin B.length) (i j : ℕ) : E :=
  resultant (conjCharpoly B σ γ s i) (conjCharpoly B σ γ t j)

/-- The conjugated characteristic polynomials are monic. -/
theorem conjCharpoly_monic (s : Fin B.length) (i : ℕ) : (conjCharpoly B σ γ s i).Monic :=
  (Matrix.charpoly_monic _).map _

/-- The conjugated characteristic polynomial of the block `s` has degree `m_s`. -/
theorem natDegree_conjCharpoly (s : Fin B.length) (i : ℕ) :
    (conjCharpoly B σ γ s i).natDegree = B.size s := by
  rw [conjCharpoly, natDegree_map_eq_of_injective (σ ^ i).toRingHom.injective,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- A product of leading coefficients of conjugated characteristic polynomials is nonzero (it
is `1`). -/
theorem prod_leadingCoeff_conjCharpoly_ne_zero {ι : Type*} (S : Finset ι)
    (f : ι → Fin B.length) (g : ι → ℕ) :
    ∏ s ∈ S, (conjCharpoly B σ γ (f s) (g s)).leadingCoeff ≠ 0 := by
  rw [Finset.prod_eq_one fun s _ => (conjCharpoly_monic B σ γ (f s) (g s)).leadingCoeff]
  exact one_ne_zero

/-- The characteristic polynomial of `σ^i` applied to the block diagonal element is the
product of the conjugated characteristic polynomials of the blocks. -/
theorem charpoly_entrywiseAut_leviEmbedding (i : ℕ) :
    (entrywiseAut (σ ^ i) m (B.leviEmbedding E γ)).val.charpoly =
      ∏ s, conjCharpoly B σ γ s i := by
  rw [charpoly_entrywiseAut, charpoly_leviEmbedding, Polynomial.map_prod]
  rfl

/-- Multiplicativity of resultants: `Δ̃` of a block diagonal element is the product over the
pairs `i < j` and over all pairs of blocks of `r(σ^i γ_s, σ^j γ_t)`. -/
theorem cyclicResultantProduct_leviEmbedding (d : ℕ) :
    cyclicResultantProduct σ d (B.leviEmbedding E γ) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ∏ s, ∏ t, blockResultant B σ γ s t i j := by
  unfold cyclicResultantProduct
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  unfold charpolyResultant
  rw [charpoly_entrywiseAut_leviEmbedding, charpoly_entrywiseAut_leviEmbedding,
    resultant_prod_left _ _ _ _
      (prod_leadingCoeff_conjCharpoly_ne_zero B σ γ _ (fun s => s) (fun _ => (i : ℕ))) le_rfl]
  refine Finset.prod_congr rfl fun s _ => ?_
  exact resultant_prod_right _ _ (fun t => conjCharpoly B σ γ t j) _ le_rfl
    (prod_leadingCoeff_conjCharpoly_ne_zero B σ γ _ (fun t => t) (fun _ => (j : ℕ)))

/-- `Δ̃` of a block. -/
theorem cyclicResultantProduct_block (d : ℕ) (s : Fin B.length) :
    cyclicResultantProduct σ d (γ s) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, blockResultant B σ γ s s i j := by
  unfold cyclicResultantProduct
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  unfold charpolyResultant
  rw [charpoly_entrywiseAut, charpoly_entrywiseAut]
  rfl

/-- Exchanging the arguments of a resultant of degrees `m_t` and `m_s` costs `(-1)^{m_s m_t}`. -/
theorem blockResultant_swap (s t : Fin B.length) (i j : ℕ) :
    blockResultant B σ γ t s i j =
      (-1) ^ (B.size s * B.size t) * blockResultant B σ γ s t j i := by
  unfold blockResultant
  have hsign : ((-1 : E) ^ ((conjCharpoly B σ γ t i).natDegree *
      (conjCharpoly B σ γ s j).natDegree)) = (-1) ^ (B.size s * B.size t) := by
    rw [natDegree_conjCharpoly, natDegree_conjCharpoly, Nat.mul_comm]
  rw [resultant_comm, hsign]

/-- A resultant of two blocks conjugated by the same power of `σ` is the conjugate of the
resultant. -/
theorem blockResultant_diag (s t : Fin B.length) (i : ℕ) :
    blockResultant B σ γ s t i i =
      (σ ^ i) (resultant (γ s).val.charpoly (γ t).val.charpoly) := by
  unfold blockResultant conjCharpoly
  rw [natDegree_map_eq_of_injective (σ ^ i).toRingHom.injective,
    natDegree_map_eq_of_injective (σ ^ i).toRingHom.injective, resultant_map_map]
  rfl

/-- The diagonal product `∏_i r(σ^i γ_s, σ^i γ_t)` is `N_{E/F}(Res(P_s, P_t))`, the norm of the
resultant of the characteristic polynomials of `γ_s` and `γ_t`. -/
theorem prod_blockResultant_diag {d : ℕ} (hσ : IsCyclicAlgebra σ d) (s t : Fin B.length) :
    ∏ i : Fin d, blockResultant B σ γ s t i i =
      algebraMap F E (Algebra.norm F (resultant (γ s).val.charpoly (γ t).val.charpoly)) := by
  simp_rw [blockResultant_diag]
  exact Langlands.BaseChange.prod_pow_apply_eq_norm hσ _

/-- The product over all conjugates of the characteristic polynomial of a block is fixed by
the Galois action: it is the characteristic polynomial of the restriction of scalars. -/
theorem map_prod_conjCharpoly {d : ℕ} (hσ : IsCyclicAlgebra σ d)
    (bas : Module.Basis (Fin d) F E) (t : Fin B.length) (i : ℕ) :
    (∏ j : Fin d, conjCharpoly B σ γ t j).map (σ ^ i).toRingHom =
      ∏ j : Fin d, conjCharpoly B σ γ t j := by
  have hq : (restrictionMatrixAlgHom bas (B.size t) (γ t).val).charpoly.map (algebraMap F E) =
      ∏ j : Fin d, conjCharpoly B σ γ t j := by
    rw [charpoly_restrictionMatrixAlgHom_eq_prod bas (fun j : Fin d => σ ^ (j : ℕ))
      (cyclicPowers_injective hσ)]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Matrix.charpoly_map _ _
  rw [← hq, Polynomial.map_map]
  congr 1
  ext x
  exact (σ ^ i).commutes x

/-- The full product `∏_{i,j} r(σ^i γ_s, σ^j γ_t)` is `N_{E/F}(Res(P_s, Q_t))`, the norm of the
resultant of the characteristic polynomial `P_s` of `γ_s` and the product
`Q_t = ∏_j σ^j P_t` of the conjugate characteristic polynomials of `γ_t`. -/
theorem prod_prod_blockResultant {d : ℕ} (hσ : IsCyclicAlgebra σ d)
    (bas : Module.Basis (Fin d) F E) (s t : Fin B.length) :
    ∏ i : Fin d, ∏ j : Fin d, blockResultant B σ γ s t i j =
      algebraMap F E (Algebra.norm F
        (resultant (γ s).val.charpoly (∏ j : Fin d, conjCharpoly B σ γ t j))) := by
  rw [← Langlands.BaseChange.prod_pow_apply_eq_norm hσ]
  refine Finset.prod_congr rfl fun i _ => ?_
  set Q := ∏ j : Fin d, conjCharpoly B σ γ t j with hQdef
  set τ : E →+* E := (σ ^ (i : ℕ)).toRingHom with hτ
  have hQ : Q.map τ = Q := map_prod_conjCharpoly B σ γ hσ bas t i
  have h1 : ∏ j : Fin d, blockResultant B σ γ s t i j =
      resultant (conjCharpoly B σ γ s i) Q := by
    unfold blockResultant
    rw [hQdef, resultant_prod_right Finset.univ (conjCharpoly B σ γ s i)
      (fun j : Fin d => conjCharpoly B σ γ t j) _ le_rfl
      (prod_leadingCoeff_conjCharpoly_ne_zero B σ γ Finset.univ (fun _ : Fin d => t)
        (fun j : Fin d => (j : ℕ)))]
  have h2 : resultant (conjCharpoly B σ γ s i) Q =
      resultant ((γ s).val.charpoly.map τ) (Q.map τ) := by
    rw [hQ]
    rfl
  have h3 : resultant ((γ s).val.charpoly.map τ) (Q.map τ) =
      τ (resultant (γ s).val.charpoly Q) := by
    rw [natDegree_map_eq_of_injective τ.injective, natDegree_map_eq_of_injective τ.injective,
      resultant_map_map]
  rw [h1, h2, h3]
  rfl

/-- The cross terms of a pair of blocks: the product over `i < j` of
`r(σ^i γ_s, σ^j γ_t) r(σ^i γ_t, σ^j γ_s)`, times the diagonal product `∏_i r(σ^i γ_s, σ^i γ_t)`,
is `(-1)^{m_s m_t k}` times the full product `∏_{i,j} r(σ^i γ_s, σ^j γ_t)`, where `k` is the
number of pairs `i < j`. -/
theorem cross_mul_diag {d : ℕ} (s t : Fin B.length) :
    (∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
        (blockResultant B σ γ s t i j * blockResultant B σ γ t s i j)) *
      ∏ i : Fin d, blockResultant B σ γ s t i i =
    (-1) ^ (B.size s * B.size t * ∑ i : Fin d, (Finset.Ioi i).card) *
      ∏ i : Fin d, ∏ j : Fin d, blockResultant B σ γ s t i j := by
  rw [prod_prod_eq_diag_mul_pairs (fun i j : Fin d => blockResultant B σ γ s t i j)]
  have h (i : Fin d) : ∏ j ∈ Finset.Ioi i,
      (blockResultant B σ γ s t i j * blockResultant B σ γ t s i j) =
      (-1) ^ (B.size s * B.size t * (Finset.Ioi i).card) *
        ∏ j ∈ Finset.Ioi i, (blockResultant B σ γ s t i j * blockResultant B σ γ s t j i) := by
    have hj (j : Fin d) : blockResultant B σ γ s t i j * blockResultant B σ γ t s i j =
        (-1) ^ (B.size s * B.size t) *
          (blockResultant B σ γ s t i j * blockResultant B σ γ s t j i) := by
      rw [blockResultant_swap B σ γ s t]
      ring
    rw [Finset.prod_congr rfl fun j _ => hj j, Finset.prod_mul_distrib, Finset.prod_const,
      ← pow_mul]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  ring

/-- **Henniart–Lemaire 3.6, the resultant computation.** If the resultants of the
characteristic polynomials of distinct blocks are nonzero, `Δ̃` of the block diagonal element
is the product of the `Δ̃` of the blocks, times `(-1)^{(Σ_{s<t} m_s m_t) d(d-1)/2}`, times a
norm from `E`. -/
theorem cyclicResultantProduct_leviEmbedding_eq {d : ℕ} (hσ : IsCyclicAlgebra σ d)
    (bas : Module.Basis (Fin d) F E)
    (hcop : ∀ s t, s ≠ t → resultant (γ s).val.charpoly (γ t).val.charpoly ≠ 0) :
    cyclicResultantProduct σ d (B.leviEmbedding E γ) =
      (∏ s, cyclicResultantProduct σ d (γ s)) *
        (-1) ^ ((∑ s, ∑ t ∈ Finset.Ioi s, B.size s * B.size t) * (d * (d - 1) / 2)) *
        algebraMap F E (Algebra.norm F (∏ s, ∏ t ∈ Finset.Ioi s,
          resultant (γ s).val.charpoly (∏ j : Fin d, conjCharpoly B σ γ t j) /
            resultant (γ s).val.charpoly (γ t).val.charpoly)) := by
  -- the cross terms of one pair of distinct blocks
  have hcross (s t : Fin B.length) (hst : s ≠ t) :
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i,
          (blockResultant B σ γ s t i j * blockResultant B σ γ t s i j) =
        (-1) ^ (B.size s * B.size t * (d * (d - 1) / 2)) *
          algebraMap F E (Algebra.norm F
            (resultant (γ s).val.charpoly (∏ j : Fin d, conjCharpoly B σ γ t j) /
              resultant (γ s).val.charpoly (γ t).val.charpoly)) := by
    have h := cross_mul_diag B σ γ (d := d) s t
    rw [prod_blockResultant_diag B σ γ hσ, prod_prod_blockResultant B σ γ hσ bas,
      sum_card_Ioi] at h
    have hy : algebraMap F E (Algebra.norm F
        (resultant (γ s).val.charpoly (γ t).val.charpoly)) ≠ 0 := by
      rw [← Langlands.BaseChange.prod_pow_apply_eq_norm hσ]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (_root_.map_ne_zero _).mpr (hcop s t hst)
    rw [eq_div_iff hy |>.mpr h, ← Langlands.BaseChange.prod_pow_apply_eq_norm hσ, ← Langlands.BaseChange.prod_pow_apply_eq_norm hσ,
      ← Langlands.BaseChange.prod_pow_apply_eq_norm hσ, mul_div_assoc, ← Finset.prod_div_distrib]
    simp_rw [map_div₀]
  rw [cyclicResultantProduct_leviEmbedding]
  simp_rw [cyclicResultantProduct_block]
  simp_rw [prod_prod_eq_diag_mul_pairs (fun s t => blockResultant B σ γ s t _ _)]
  rw [Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    prod_pairs_prod_comm Finset.univ (fun s i j => blockResultant B σ γ s s i j),
    prod_pairs_prod_comm Finset.univ
      (fun s i j => ∏ t ∈ Finset.Ioi s,
        (blockResultant B σ γ s t i j * blockResultant B σ γ t s i j))]
  simp_rw [prod_pairs_prod_comm (Finset.Ioi _)
      (fun t i j => blockResultant B σ γ _ t i j * blockResultant B σ γ t _ i j)]
  rw [mul_assoc]
  congr 1
  rw [Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun t ht =>
      hcross s t (ne_of_lt (Finset.mem_Ioi.mp ht))]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [map_prod, map_prod]
  simp_rw [map_prod]
  congr 1
  simp_rw [Finset.sum_mul]

end Resultant

/-! ### The second factor -/

section FactorTwo

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]

/-- The characteristic polynomials of distinct blocks of a regular semisimple block diagonal
element have nonzero resultant. -/
theorem resultant_charpoly_ne_zero {m : ℕ} (B : BlockShape m) (γ : B.Levi E)
    (hreg : IsRegularSemisimple (B.leviEmbedding E γ)) (s t : Fin B.length) (hst : s ≠ t) :
    Polynomial.resultant (γ s).val.charpoly (γ t).val.charpoly ≠ 0 := by
  apply Polynomial.resultant_ne_zero
  have hDvd : (γ s).val.charpoly * (γ t).val.charpoly ∣ (B.leviEmbedding E γ).val.charpoly := by
    rw [charpoly_leviEmbedding]
    simpa only [Finset.prod_pair hst] using
      Finset.prod_dvd_prod_of_subset {s, t} Finset.univ
        (fun r => (γ r).val.charpoly) (Finset.subset_univ _)
  exact (Polynomial.Separable.of_dvd hreg hDvd).isCoprime

/-- **The factor `κ(e₀ Δ̃(γ))`.** For `γ` in the block Levi subgroup whose image in `GL_{md}(F)`
is regular semisimple, and `e₀ = h ∏_s e_s`,
`κ(e₀ Δ̃(γ)) = κ(h ε) ∏_s κ(e_s Δ̃(γ_s))` with `ε = inductionBlockSign F B d`. -/
theorem inductionTransferFactorTwo_leviEmbedding [FiniteDimensional F E] (σ : E ≃ₐ[F] E)
    {d m : ℕ} (hσ : IsCyclicAlgebra σ d) (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) (bas : Module.Basis (Fin d) F E)
    (B : BlockShape m) (e : Fin B.length → E) (he : ∀ s, e s ≠ 0)
    (hpar : ∀ s, σ (e s) = (-1) ^ (B.size s * (d - 1)) * e s) (h : Fˣ) (e₀ : E)
    (he₀ : algebraMap F E (h : F) * ∏ s, e s = e₀) (γ : B.Levi E)
    (hreg : IsRegularSemisimple (restrictionEmbedding bas m (B.leviEmbedding E γ)))
    (hregH : IsRegularSemisimple (B.leviEmbedding E γ))
    (hregBlocks : ∀ s, IsRegularSemisimple (restrictionEmbedding bas (B.size s) (γ s))) :
    inductionTransferFactorTwo κ σ d e₀ (B.leviEmbedding E γ) =
      ((κ (h * inductionBlockSign F B d) : Circle) : ℂ) *
        ∏ s, inductionTransferFactorTwo κ σ d (e s) (γ s) := by
  have hΔ := cyclicResultantProduct_leviEmbedding_eq B σ γ hσ bas
    (resultant_charpoly_ne_zero B γ hregH)
  set z := ∏ s, ∏ t ∈ Finset.Ioi s,
    Polynomial.resultant (γ s).val.charpoly (∏ j : Fin d, conjCharpoly B σ γ t j) /
      Polynomial.resultant (γ s).val.charpoly (γ t).val.charpoly with hz_def
  have hΓ0 := cyclicResultantProduct_ne_zero_of_regular_restriction bas hσ _ hreg
  have hNz : Algebra.norm F z ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hΔ
    exact hΓ0 hΔ
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero] at hNz
    exact hNz rfl
  have hblock (s : Fin B.length) := AuxiliaryTransfer.exists_algebraMap_eq_mul_cyclicResultantProduct
    hσ (γ s) (cyclicResultantProduct_ne_zero_of_regular_restriction bas hσ (γ s) (hregBlocks s))
    (he s) (hpar s)
  choose u hu using hblock
  let N : Fˣ := Units.mk0 (Algebra.norm F z) hNz
  have hN : κ N = 1 := by
    have hmem : N ∈ κ.ker := by
      rw [hκ]
      exact ⟨Units.mk0 z hz, Units.ext rfl⟩
    exact hmem
  have hsign : algebraMap F E ((inductionBlockSign F B d : Fˣ) : F) =
      (-1) ^ ((∑ s, ∑ t ∈ Finset.Ioi s, B.size s * B.size t) * (d * (d - 1) / 2)) := by
    simp [inductionBlockSign]
  have ha : algebraMap F E ((h * inductionBlockSign F B d * N * ∏ s, u s : Fˣ) : F) =
      e₀ * cyclicResultantProduct σ d (B.leviEmbedding E γ) := by
    rw [hΔ, ← he₀]
    simp only [Units.val_mul, Units.coe_prod, map_mul, map_prod, hu, hsign, N, Units.val_mk0,
      Finset.prod_mul_distrib]
    ring
  rw [inductionTransferFactorTwo_eq_of_algebraMap κ e₀ ha]
  rw [Finset.prod_congr rfl fun s _ => inductionTransferFactorTwo_eq_of_algebraMap κ (e s) (hu s)]
  rw [map_mul, map_mul, hN, mul_one, map_prod]
  have hc : ∀ x : Circle, (x : ℂ) = Circle.coeHom x := fun _ => rfl
  rw [hc, hc, map_mul, map_prod]
  rfl

end FactorTwo

/-! ### Restriction of scalars of a block diagonal element -/

section Restriction

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d : ℕ}

/-- The coordinate `(a, k)` of the block `i` of `scaledBlockShape B d` is the `k`-th coordinate
over `F` of the coordinate `a` of the block `i` of `B`. -/
theorem scaledBlockShape_index_finProd {m : ℕ} (B : BlockShape m) (hd : 0 < d)
    (i : Fin B.length) (a : Fin (B.size i)) (k : Fin d) :
    (scaledBlockShape B d hd).index i (finProdFinEquiv (a, k)) =
      finProdFinEquiv (B.index i a, k) := by
  apply Fin.ext
  change ((finSigmaFinEquiv (n := fun j => B.size j * d) ⟨i, finProdFinEquiv (a, k)⟩ :
      Fin (∑ j, B.size j * d)) : ℕ) =
    k.val + d * ((finSigmaFinEquiv (n := B.size) ⟨i, a⟩ : Fin (∑ j, B.size j)) : ℕ)
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, finProdFinEquiv_apply_val,
    ← Finset.sum_mul]
  ring

/-- The image in `GL_{md}(F)` of the block diagonal element of `GL_m(E)` with blocks `γ_a` is the
block diagonal element of the shape `scaledBlockShape B d` with blocks
`restrictionEmbedding b m_a γ_a`. -/
theorem restrictionEmbedding_leviEmbedding_eq (b : Module.Basis (Fin d) F E) {m : ℕ}
    (B : BlockShape m) (hd : 0 < d) (γ : B.Levi E) :
    restrictionEmbedding b m (B.leviEmbedding E γ) =
      (scaledBlockShape B d hd).leviEmbedding F
        (fun a => restrictionEmbedding b (B.size a) (γ a)) := by
  apply Units.ext
  apply Matrix.ext
  intro p q
  obtain ⟨⟨s, k⟩, rfl⟩ := (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).surjective p
  obtain ⟨⟨t, l⟩, rfl⟩ := (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d)).surjective q
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective s
  obtain ⟨⟨j, c⟩, rfl⟩ := B.indexEquiv.surjective t
  change (restrictionEmbedding b m (B.leviEmbedding E γ)).val
      (finProdFinEquiv (B.index i a, k)) (finProdFinEquiv (B.index j c, l)) =
    ((scaledBlockShape B d hd).leviEmbedding F
        (fun a => restrictionEmbedding b (B.size a) (γ a))).val
      (finProdFinEquiv (B.index i a, k)) (finProdFinEquiv (B.index j c, l))
  rw [restrictionEmbedding_finProd, ← scaledBlockShape_index_finProd B hd i a k,
    ← scaledBlockShape_index_finProd B hd j c l]
  by_cases hij : i = j
  · subst hij
    rw [BlockShape.leviEmbedding_apply_same, BlockShape.leviEmbedding_apply_same,
      restrictionEmbedding_finProd]
  · rw [BlockShape.leviEmbedding_apply_ne (B := B) (R := E) (hij := hij),
      BlockShape.leviEmbedding_apply_ne (B := scaledBlockShape B d hd) (R := F) (hij := hij)]
    simp

/-- If the image of a block diagonal element in `GL_{md}(F)` is regular semisimple, then the
element is regular semisimple in `GL_m(E)` and the images of its blocks are regular
semisimple. -/
theorem isRegularSemisimple_of_restriction {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) {m : ℕ} (B : BlockShape m) (γ : B.Levi E)
    (hreg : IsRegularSemisimple (restrictionEmbedding b m (B.leviEmbedding E γ))) :
    IsRegularSemisimple (B.leviEmbedding E γ) ∧
      ∀ s, IsRegularSemisimple (restrictionEmbedding b (B.size s) (γ s)) := by
  constructor
  · have h := (separable_charpoly_entrywiseAut_of_regular_restriction b hσ _ hreg).1
      ⟨0, hσ.pos⟩
    simpa only [pow_zero, entrywiseAut_one_apply] using h
  · intro s
    rw [restrictionEmbedding_leviEmbedding_eq b B hσ.pos] at hreg
    exact isRegularSemisimple_block (scaledBlockShape B d hσ.pos) hreg s

end Restriction

/-! ### The first factor -/

section FactorOne

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E]

/-- **The positive factor.** `Δ^1(γ) |N D_{H/M_H}(γ)|^{1/2} = ∏_a Δ^1(γ_a) |D_{G/M_G}(γ)|^{1/2}`. -/
theorem inductionTransferFactorOne_leviEmbedding {d m : ℕ} (hd : 0 < d)
    (bas : Module.Basis (Fin d) F E) (B : BlockShape m) (γ : B.Levi E)
    (hreg : IsRegularSemisimple (restrictionEmbedding bas m (B.leviEmbedding E γ)))
    (hregH : IsRegularSemisimple (B.leviEmbedding E γ)) :
    inductionTransferFactorOne bas (B.leviEmbedding E γ) *
        Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
          (Algebra.norm F (relativeParabolicDiscriminant B E γ))) =
      (∏ s, inductionTransferFactorOne bas (γ s)) *
        Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
          (relativeParabolicDiscriminant (scaledBlockShape B d hd) F
            (fun s => restrictionEmbedding bas (B.size s) (γ s)))) := by
  set absF := LocalField.residueNormalizedAbsoluteValue F
  set LR : (scaledBlockShape B d hd).Levi F :=
    fun s => restrictionEmbedding bas (B.size s) (γ s) with hLR
  have hres := restrictionEmbedding_leviEmbedding_eq bas B hd γ
  have hregG : IsRegularSemisimple ((scaledBlockShape B d hd).leviEmbedding F LR) :=
    hres ▸ hreg
  have hDG : weylDiscriminant (restrictionEmbedding bas m (B.leviEmbedding E γ)) =
      (∏ s, weylDiscriminant (LR s)) * relativeParabolicDiscriminant (scaledBlockShape B d hd) F LR := by
    rw [hres]
    exact weylDiscriminant_leviEmbedding _ LR
      (isRegularSemisimple_block (scaledBlockShape B d hd) hregG)
  have hDH : weylDiscriminant (B.leviEmbedding E γ) =
      (∏ s, weylDiscriminant (γ s)) * relativeParabolicDiscriminant B E γ :=
    weylDiscriminant_leviEmbedding B γ (isRegularSemisimple_block B hregH)
  have hRH : Real.sqrt (absF (Algebra.norm F (relativeParabolicDiscriminant B E γ))) ≠ 0 := by
    refine (Real.sqrt_pos.mpr (absF.pos_iff.mpr ?_)).ne'
    exact Algebra.norm_ne_zero_iff.mpr (relativeParabolicDiscriminant_ne_zero B hregH)
  unfold inductionTransferFactorOne
  rw [hDG, hDH, map_mul, map_prod, map_mul, map_prod, map_mul, map_prod,
    Real.sqrt_mul (Finset.prod_nonneg fun _ _ => absF.nonneg _),
    Real.sqrt_mul (Finset.prod_nonneg fun _ _ => absF.nonneg _),
    Real.sqrt_prod _ fun _ _ => absF.nonneg _, Real.sqrt_prod _ fun _ _ => absF.nonneg _,
    Finset.prod_div_distrib, div_mul_eq_mul_div, mul_div_mul_right _ _ hRH,
    div_mul_eq_mul_div]

end FactorOne

end LeviTransferFactor

open LeviTransferFactor in
/-- **Henniart–Lemaire (2010), 3.6.** The transfer factor of cyclic automorphic induction at a
point `γ` of the block Levi subgroup `M_H` of `GL_m(E)`, regular semisimple in `GL_{md}(F)`,
compared with the product of the block transfer factors:
`Δ_{e₀}(γ) |N_{E/F} D_{H/M_H}(γ)|_F^{1/2} = κ(h ε) ∏_a Δ_{e_a}(γ_a) |D_{G/M_G}(γ)|_F^{1/2}`. -/
theorem cyclicInductionLeviTransferFactor : CyclicInductionLeviTransferFactorStatement.{u, v} := by
  intro F _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc κ hκ b B e he hpar h e₀ he₀ γ hreg
  obtain ⟨hregH, hregBlocks⟩ := isRegularSemisimple_of_restriction hcyc b B γ hreg
  have hOne := inductionTransferFactorOne_leviEmbedding hcyc.pos b B γ hreg hregH
  have hTwo := inductionTransferFactorTwo_leviEmbedding σ₀ hcyc κ hκ b B e he hpar h e₀ he₀ γ
    hreg hregH hregBlocks
  simp only [inductionTransferFactor, hTwo, Finset.prod_mul_distrib]
  have hc := congrArg Complex.ofReal hOne
  push_cast at hc ⊢
  linear_combination
    (((κ (h * inductionBlockSign F B d) : Circle) : ℂ) *
      ∏ s, inductionTransferFactorTwo κ σ₀ d (e s) (γ s)) * hc

end Langlands.BaseChange
