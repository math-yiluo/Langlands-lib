import Langlands.BaseChange.CyclicInductionEllipticity
import Langlands.BaseChange.CyclicInductionGaloisConjugator
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.BaseChange.LeviClassSystem

/-! # The classes above a regular elliptic restriction of scalars -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open _root_.Langlands.Polynomial Langlands.JacquetLanglands

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {m d : ℕ}

private theorem isConj_iff_charpoly_eq_of_regular {K : Type*} [Field K]
    {x y : GeneralLinear m K} (hx : IsRegularSemisimple x) :
    IsConj x y ↔ x.val.charpoly = y.val.charpoly := by
  rw [isConj_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩
    simpa only [inv_inv] using (charpoly_conj g⁻¹ x).symm
  · intro h
    obtain ⟨g, hg⟩ := exists_matrix_conj_of_charpoly_eq_of_separable x.val y.val hx h.symm
    exact ⟨g, Units.ext hg⟩

/-- A regular elliptic conjugacy class of the larger group that meets the smaller
 group meets it in the distinct classes of the Galois conjugates of any point of
 intersection. -/
theorem isConj_restrictionEmbedding_iff {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E)
    {x y : GeneralLinear m E} (hx : IsRegularElliptic (restrictionEmbedding b m x)) :
    IsConj (restrictionEmbedding b m x) (restrictionEmbedding b m y) ↔
      ∃! i : Fin d, IsConj (entrywiseAut (σ ^ (i : ℕ)) m x) y := by
  classical
  let G := restrictionEmbedding b m
  let xᵢ (i : Fin d) := entrywiseAut (σ ^ (i : ℕ)) m x
  let yᵢ (i : Fin d) := entrywiseAut (σ ^ (i : ℕ)) m y
  let p (i : Fin d) := (xᵢ i).val.charpoly
  have hconj (i : Fin d) : IsConj (G x) (G (xᵢ i)) :=
    isConj_iff.mpr ⟨_, (restrictionEmbedding_entrywiseAut_eq_conj b _ x).symm⟩
  have hreg (i : Fin d) : IsRegularSemisimple (xᵢ i) := by
    apply isRegularSemisimple_of_restrictionEmbedding hσ b
    rw [show G (xᵢ i) = _ from restrictionEmbedding_entrywiseAut_eq_conj b (σ ^ (i : ℕ)) x]
    simpa only [inv_inv] using isRegularSemisimple_conj hx.1
      (cyclicInductionGaloisConjugator b m (σ ^ (i : ℕ)))⁻¹
  have hprodX : ((G x).val.charpoly.map (algebraMap F E)) = ∏ i, p i :=
    charpoly_restrictionMatrixAlgHom hσ b x.val
  have hprodY : ((G y).val.charpoly.map (algebraMap F E)) = ∏ i, (yᵢ i).val.charpoly :=
    charpoly_restrictionMatrixAlgHom hσ b y.val
  constructor
  · intro hc
    have hpoly := (isConj_iff_charpoly_eq_of_regular hx.1).mp hc
    have hy : IsRegularElliptic (G y) := by
      change (G y).val.charpoly.Separable ∧ Irreducible (G y).val.charpoly
      rw [← hpoly]
      exact hx
    have hyI := ((isRegularElliptic_restrictionEmbedding_iff hσ b hy.1).mp hy).2
    have hprod : ∏ i, (yᵢ i).val.charpoly = ∏ i, p i := by
      rw [← hprodY, ← hprodX, hpoly]
    have hdiv : y.val.charpoly ∣ ∏ i, p i := by
      rw [← hprod]
      let i₀ : Fin d := ⟨0, hσ.pos⟩
      have hi₀ : yᵢ i₀ = y := by
        dsimp only [yᵢ, i₀]
        rw [pow_zero, entrywiseAut_one_apply]
      simpa only [hi₀] using
        (Finset.dvd_prod_of_mem (fun i => (yᵢ i).val.charpoly) (Finset.mem_univ i₀))
    obtain ⟨i, _, hi⟩ := (hyI.prime.dvd_finsetProd_iff p).mp hdiv
    have heq : p i = y.val.charpoly := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Matrix.charpoly_monic _) (Matrix.charpoly_monic _) hi (by simp [p])
    refine ⟨i, (isConj_iff_charpoly_eq_of_regular (hreg i)).mpr heq, fun j hj => ?_⟩
    by_contra hne
    have hsep : (∏ i, p i).Separable := hprodX ▸ hx.1.map
    have hpair : p j * p i ∣ ∏ i, p i := by
      have hdvd := Finset.prod_dvd_prod_of_subset {j, i} Finset.univ p (Finset.subset_univ _)
      rwa [Finset.prod_pair hne] at hdvd
    have hcop := (hsep.of_dvd hpair).isCoprime
    have heq' : p j = y.val.charpoly := (isConj_iff_charpoly_eq_of_regular (hreg j)).mp hj
    have hcop' : IsCoprime y.val.charpoly y.val.charpoly := by
      rw [heq, heq'] at hcop
      exact hcop
    exact hyI.not_isUnit (isCoprime_self.mp hcop')
  · rintro ⟨i, hi, _⟩
    exact (hconj i).trans (G.map_isConj hi)

end Langlands.BaseChange
