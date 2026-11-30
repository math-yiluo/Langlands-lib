import Langlands.AbelianScheme.Basic
import Langlands.AbelianScheme.FieldFiniteKernelIsogenyProof
import Langlands.AbelianScheme.IsogenyInverse
import Langlands.GroupScheme.FiniteFlatKernelTorsion

/-! # Quasi-inverses of isogenies and quasi-sections from finite kernels -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k]

/-- An isogeny `l : A ⟶ A'` of abelian varieties over a field has a quasi-inverse: some
`ψ : A' ⟶ A` and positive integer `n` with `ψ ≫ l = n • 𝟙 A'` and `l ≫ ψ = n • 𝟙 A`. -/
theorem exists_quasiInverse_of_isIsogeny {A A' : AbelianScheme (Spec (.of k))} (l : A ⟶ A')
    (hl : GroupScheme.IsIsogeny (groupHom l)) :
    ∃ (ψ : A' ⟶ A) (n : ℕ), 0 < n ∧ ψ ≫ l = n • 𝟙 A' ∧ l ≫ ψ = n • 𝟙 A := by
  let K := GroupScheme.kernel (groupHom l)
  let hpb := GroupScheme.kernel_isPullback_scheme (groupHom l)
  have : IsFinite K.X.hom := MorphismProperty.of_isPullback hpb hl.1
  have : Flat K.X.hom := MorphismProperty.of_isPullback hpb hl.2.1
  obtain ⟨N, hN, hpt⟩ := GroupScheme.exists_pow_eq_one_of_isFinite_of_flat K
  have hmul : GroupScheme.multiplication K (N : ℤ) = 1 := by
    apply Grp.hom_ext
    simpa only [GroupScheme.multiplication_hom, Grp.Hom.hom_one,
      Mon.Hom.hom_one, zpow_natCast] using hpt K.X (𝟙 K.X)
  refine ⟨Additive.ofMul (GroupScheme.descent hl hmul), N, hN, ?_, ?_⟩
  · change Additive.ofMul (GroupScheme.descent hl hmul ≫ groupHom l) =
      (N : ℕ) • Additive.ofMul (𝟙 A'.toGrp)
    rw [GroupScheme.descent_comp, ← natCast_zsmul, ← ofMul_zpow]
    rfl
  · change Additive.ofMul (groupHom l ≫ GroupScheme.descent hl hmul) =
      (N : ℕ) • Additive.ofMul (𝟙 A.toGrp)
    rw [GroupScheme.comp_descent, ← natCast_zsmul, ← ofMul_zpow]
    rfl

variable {A B : AbelianScheme (Spec (.of k))}

/-- If `g ≫ f` has finite scheme kernel, then some `h : B ⟶ A` satisfies
`h ≫ f = n • 𝟙 B` for a positive integer `n`. -/
theorem exists_comp_eq_nsmul_of_isFinite_kernel (f : A ⟶ B) (g : B ⟶ A)
    (hfin : IsFinite (GroupScheme.kernel (groupHom (g ≫ f))).X.hom) :
    ∃ (h : B ⟶ A) (n : ℕ), 0 < n ∧ h ≫ f = n • 𝟙 B := by
  have hiso : GroupScheme.IsIsogeny (groupHom (g ≫ f)) :=
    GroupScheme.fieldFiniteKernelIsogeny k B.toGrp (groupHom (g ≫ f))
      inferInstance inferInstance inferInstance hfin
  obtain ⟨d, N, hN, hd, -⟩ := exists_quasiInverse_of_isIsogeny (g ≫ f) hiso
  exact ⟨d ≫ g, N, hN, by rw [Category.assoc, hd]⟩

end Langlands.AbelianScheme
