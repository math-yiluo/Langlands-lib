import Langlands.BaseChange.TwistedLocalDescent.Classification

/-! # The σ-elliptic locus avoids twisted conjugates of proper block parabolics -/

namespace Langlands.BaseChange

open GeneralLinear TwistedLocalDescent

universe u v

/-- Every twisted conjugate of an element in a proper standard block parabolic has
no regular elliptic norm associate. -/
theorem not_isSigmaElliptic_twistedConj_parabolic
    {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} {l n : ℕ} (hE : IsCyclicAlgebra σ l)
    (B : BlockShape n) (hB : 2 ≤ B.length) (x : GeneralLinear n E) (p : B.parabolic E) :
    ¬ IsSigmaElliptic σ l (x⁻¹ * (p : GeneralLinear n E) * entrywiseAut σ n x) := by
  classical
  rintro ⟨γ, ⟨y, hy⟩, hγ⟩
  choose m hm using fun i =>
    (cyclicNormLemma F E σ l (B.size i) hE).1 (B.leviProjection E p i)
  have hfactor : γ.val.charpoly = ∏ i, (m i).val.charpoly := by
    apply Polynomial.map_injective _ (algebraMap F E).injective
    rw [Polynomial.map_prod, ← charpoly_baseChange, ← hy, cyclicNorm_twistedConj,
      hE.pow_eq_one, entrywiseAut_one_apply, charpoly_conj, charpoly_conj]
    change (parabolicCyclicNorm σ B l p : GeneralLinear n E).val.charpoly = _
    rw [charpoly_parabolic]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨z, hz⟩ := hm i
    rw [leviProjection_parabolicCyclicNorm, ← charpoly_baseChange, ← hz, charpoly_conj]
  let i : Fin B.length := ⟨0, by omega⟩
  let j : Fin B.length := ⟨1, by omega⟩
  have hji : j ≠ i := by
    intro he
    have := congrArg Fin.val he
    simp [i, j] at this
  have hnonunit (a : Fin B.length) : ¬ IsUnit (m a).val.charpoly := by
    apply Polynomial.not_isUnit_of_natDegree_pos
    simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using B.positive a
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hfactor
  rcases hγ.2.isUnit_or_isUnit hfactor with hi | hrest
  · exact hnonunit i hi
  · have hdiv : (m j).val.charpoly ∣ ∏ a ∈ Finset.univ.erase i, (m a).val.charpoly :=
      Finset.dvd_prod_of_mem (fun a : Fin B.length => (m a).val.charpoly)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    exact hnonunit j (isUnit_of_dvd_unit hdiv hrest)

end Langlands.BaseChange
