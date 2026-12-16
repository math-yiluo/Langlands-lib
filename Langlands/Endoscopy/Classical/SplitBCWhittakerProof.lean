import Langlands.Endoscopy.Classical.SplitBCCoordinateProof

/-! # Restrictions of the pinned Whittaker characters in split types B and C -/

namespace Langlands.Endoscopy.SplitBC

universe u
variable {F : Type u} [Field F] {n : ℕ} (b : Family) (ψ : AddChar F ℂ)

/-- The pinned character reads the sum of the first `n` adjacent entries. -/
theorem whittaker_val (a : unipotent b n F) :
    (whittaker b n ψ a).val = ψ (∑ i : Fin n, a.val.val (row b i) (nextCol b i)) := by
  change ψ (((∏ i : Fin n, coordinate b i) a).toAdd) = _
  simp only [MonoidHom.finsetProd_apply, toAdd_prod, coordinate_toAdd]

/-- Pullback along any pinned simple root recovers the original additive character. -/
theorem whittaker_comp_rootHom (i : Fin n) (h : RootLaws b F i) :
    (whittaker b n ψ).comp (rootHom b i h) = ψ.toMonoidHom.toHomUnits := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  rw [MonoidHom.comp_apply, whittaker_val]
  change ψ (∑ j : Fin n, rootMatrix b i x.toAdd (row b j) (nextCol b j)) = ψ x.toAdd
  simp [rootMatrix_adjacent]

/-- Nontriviality of the additive character gives genericity for both families. -/
theorem whittakerStatement : WhittakerStatement.{u} := by
  intro F _ _ b n ψ hψ
  refine ⟨whittaker_val b ψ, ?_⟩
  intro i h
  have heq := whittaker_comp_rootHom b ψ i h
  refine ⟨heq, ?_⟩
  rw [heq]
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp hψ
  intro htriv
  exact hx (congrArg Units.val (DFunLike.congr_fun htriv (Multiplicative.ofAdd x)))

end Langlands.Endoscopy.SplitBC
