import Langlands.Representation.Jacquet.SlopeConjugation
import Langlands.Representation.Jacquet.SlopeFloor
import Langlands.BaseChange.CharacterDiscriminantCentralTranslation

/-! # Slope reduction of regular semisimple elements of `GL_n`

Let `F` be a nonarchimedean local field with uniformizing element `ϖ`. For every block shape
`B` of `n = m + 1` there are compact sets `Ω^B_i ⊆ GL_{n_i}(F)` such that every regular
semisimple `g ∈ GL_n(F)` is conjugate to a block-Levi element `ℓ = (ℓ_i)` for some `B`, where

- arbitrarily small compact open subgroups satisfy the Iwahori factorization and contraction
  conditions at `ℓ` relative to the upper block parabolic of `B`;
- `|D(ℓ)| = ∏_i |D(ℓ_i)| · ∏_{i < j} |det ℓ_j|^{n_i} / |det ℓ_i|^{n_j}`;
- for some `x` in the block Levi and integers `k_1 ≥ k_2 ≥ ⋯`, every
  `ω_i = ϖ^{-k_i} x_i⁻¹ ℓ_i x_i` is a regular semisimple element of `Ω^B_i` with
  `D(ω_i) = D(ℓ_i)`.

See the paired Markdown.
-/

noncomputable section

open Polynomial Topology

namespace Langlands.Jacquet

open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.BaseChange

universe u v

section Regular

variable {F : Type u} [Field F] {E : Type v} [Field E]

/-- If `y⁻¹ φ(A) y = diag(r)` over a field extension, then `A` is regular semisimple exactly
when the diagonal entries `r x` are pairwise distinct. -/
theorem isRegularSemisimple_iff_injective_of_conj (φ : F →+* E) {s : ℕ}
    (A : GeneralLinear s F) (y : GeneralLinear s E) (r : Fin s → Eˣ)
    (hA : y⁻¹ * Matrix.GeneralLinearGroup.map φ A * y = Iwasawa.diagonalUnits r) :
    IsRegularSemisimple A ↔ Function.Injective (fun x => (r x : E)) := by
  have h1 := congrArg (fun g : GeneralLinear s E => (g : Matrix (Fin s) (Fin s) E).charpoly) hA
  simp only [Units.val_mul, Matrix.coe_units_inv, Iwasawa.diagonalUnits_val,
    Matrix.charpoly_units_conj', Matrix.charpoly_diagonal] at h1
  have h2 : ((Matrix.GeneralLinearGroup.map φ A : GeneralLinear s E) :
      Matrix (Fin s) (Fin s) E) = (A : Matrix (Fin s) (Fin s) F).map φ := rfl
  rw [h2, Matrix.charpoly_map] at h1
  unfold IsRegularSemisimple
  rw [← Polynomial.separable_map φ, h1, Polynomial.separable_prod_X_sub_C_iff]

end Regular

section Reduction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Slope reduction.** For a nonarchimedean local field `F` with uniformizing element `ϖ`
there are compact sets `Ω B i ⊆ GL_{n_i}(F)`, for the block shapes `B` of `m + 1`, such that
every regular semisimple `g ∈ GL_{m+1}(F)` has the following data: a block shape `B`, an element
`P` with `P⁻¹ g P = ℓ` block diagonal, Iwahori-contracting compact open subgroups at `ℓ` in
every identity neighbourhood, the slope factorization of `|D(ℓ)|`, and `x` in the block Levi
with integers `k_i` decreasing in `i` such that every `ϖ^{-k_i} x_i⁻¹ ℓ_i x_i` is a regular
semisimple element of `Ω B i` with the Weyl discriminant of `ℓ_i`. -/
theorem exists_slope_reduction (ϖ : Fˣ)
    (hϖ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ) (m : ℕ) :
    ∃ Ω : ∀ B : BlockShape (m + 1), ∀ i : Fin B.length, Set (GeneralLinear (B.size i) F),
      (∀ B i, IsCompact (Ω B i)) ∧
      ∀ g : GeneralLinear (m + 1) F, IsRegularSemisimple g →
        ∃ (B : BlockShape (m + 1)) (P : GeneralLinear (m + 1) F) (ℓ x : B.Levi F)
          (k : Fin B.length → ℤ),
          P⁻¹ * g * P = B.leviEmbedding F ℓ ∧
          (∀ U ∈ 𝓝 (1 : GeneralLinear (m + 1) F), ∃ L : OpenSubgroup (GeneralLinear (m + 1) F),
            IsCompact (L : Set (GeneralLinear (m + 1) F)) ∧
            (L : Set (GeneralLinear (m + 1) F)) ⊆ U ∧
            IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
              (B.oppositeUnipotentSubgroup F) (B.leviEmbedding F ℓ)) ∧
          LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (B.leviEmbedding F ℓ)) =
            (∏ i, LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i))) *
              ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
                LocalField.residueNormalizedAbsoluteValue F
                    (ℓ j : Matrix (Fin (B.size j)) (Fin (B.size j)) F).det ^ B.size i /
                  LocalField.residueNormalizedAbsoluteValue F
                    (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size j ∧
          (∀ i j, i < j → k j ≤ k i) ∧
          ∀ i, GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i) ∈ Ω B i ∧
            IsRegularSemisimple (GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i)) ∧
            weylDiscriminant (GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i)) =
              weylDiscriminant (ℓ i) := by
  choose Ω hΩ hfloor using fun B : BlockShape (m + 1) => slopeFloor.{u, u} F ϖ hϖ B
  refine ⟨Ω, hΩ, fun g hg => ?_⟩
  obtain ⟨E, _, _, _, _, φ, hφ, hφv, B, P, h, d, hlevi, hh, hconj, hblock, hlt⟩ :=
    exists_slope_conjugation g hg
  obtain ⟨ℓ, hℓ⟩ := hlevi
  obtain ⟨h', hh'⟩ := hh
  have hd : (B.leviEmbedding E h')⁻¹ * Matrix.GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
      B.leviEmbedding E h' = Iwasawa.diagonalUnits d := by
    rw [hh', hℓ]
    exact hconj
  obtain ⟨x, k, hk, hxΩ⟩ := hfloor B E φ hφv ℓ h' d hd hblock hlt
  refine ⟨B, P, ℓ, x, k, hℓ.symm, fun U hU => ?_, slopeDiscriminant.{u, u} F E φ hφv B ℓ h' d hd
    hlt, hk, fun i => ⟨hxΩ i, ?_, ?_⟩⟩
  · rw [hℓ]
    exact exists_iwahoriContraction_of_conj_diagonal φ hφ B (P⁻¹ * g * P) ⟨h', hh'⟩ d hconj
      hblock hlt hU
  · -- Regularity: the diagonal entries of the scaled conjugate block are distinct.
    have hreg : IsRegularSemisimple (B.leviEmbedding F ℓ) := by
      rw [hℓ, Langlands.BaseChange.isRegularSemisimple_conj_iff]
      exact hg
    have hdinj : Function.Injective (fun z => (d z : E)) :=
      (isRegularSemisimple_iff_injective_of_conj φ _ _ d hd).1 hreg
    have hxd := conj_leviEmbedding_conj φ B ℓ h' d hd x
    have hblk := conj_block_eq_diagonalUnits B φ (x⁻¹ * ℓ * x) _ d hxd i
    have hsc := conj_scalar_mul_eq φ ((x⁻¹ * ℓ * x) i) _ _ hblk (ϖ ^ (-k i))
    have hxi : (x⁻¹ * ℓ * x) i = (x i)⁻¹ * ℓ i * x i := rfl
    rw [hxi] at hsc
    refine (isRegularSemisimple_iff_injective_of_conj φ _ _ _ hsc).2 ?_
    intro a b hab
    have hab' : (d (B.indexEquiv ⟨i, a⟩) : E) = d (B.indexEquiv ⟨i, b⟩) := by
      have hu : ((Units.map φ.toMonoidHom (ϖ ^ (-k i)) : Eˣ) : E) ≠ 0 := Units.ne_zero _
      simp only [Units.val_mul] at hab
      exact mul_left_cancel₀ hu hab
    have := B.indexEquiv.injective (hdinj hab')
    simpa using this
  · -- The Weyl discriminant is unchanged by central scaling and conjugation.
    have hc := weylDiscriminant_center_mul (GeneralLinear.scalarToCenter (ϖ ^ (-k i)))
      ((x i)⁻¹ * ℓ i * x i)
    have hcj := weylDiscriminant_conj (x i)⁻¹ (ℓ i)
    rw [inv_inv] at hcj
    exact hc.trans hcj

end Reduction

/-- **Slope reduction.** Let `F` be a nonarchimedean local field with uniformizing element `ϖ`
and `m ∈ ℕ`. There are compact sets `Ω B i ⊆ GL_{n_i}(F)`, one for each block shape `B` of
`m + 1` and each block `i`, such that every regular semisimple `g ∈ GL_{m+1}(F)` is conjugate,
`P⁻¹ g P = ℓ`, to an element `ℓ` of a block Levi `∏_i GL_{n_i}(F)` at which every identity
neighbourhood contains a compact open subgroup with the Iwahori factorization and contraction
properties for the upper block parabolic, with
`|D(ℓ)| = ∏_i |D(ℓ_i)| · ∏_{i < j} |det ℓ_j|^{n_i} / |det ℓ_i|^{n_j}`, and such that for some
`x` in the block Levi and integers `k_1 ≥ k_2 ≥ ⋯` every `ϖ^{-k_i} x_i⁻¹ ℓ_i x_i` is a regular
semisimple element of `Ω B i` with Weyl discriminant `D(ℓ_i)`. -/
def SlopeReductionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ϖ : Fˣ),
    Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ → ∀ m : ℕ,
    ∃ Ω : ∀ B : BlockShape (m + 1), ∀ i : Fin B.length, Set (GeneralLinear (B.size i) F),
      (∀ B i, IsCompact (Ω B i)) ∧
      ∀ g : GeneralLinear (m + 1) F, IsRegularSemisimple g →
        ∃ (B : BlockShape (m + 1)) (P : GeneralLinear (m + 1) F) (ℓ x : B.Levi F)
          (k : Fin B.length → ℤ),
          P⁻¹ * g * P = B.leviEmbedding F ℓ ∧
          (∀ U ∈ 𝓝 (1 : GeneralLinear (m + 1) F), ∃ L : OpenSubgroup (GeneralLinear (m + 1) F),
            IsCompact (L : Set (GeneralLinear (m + 1) F)) ∧
            (L : Set (GeneralLinear (m + 1) F)) ⊆ U ∧
            IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
              (B.oppositeUnipotentSubgroup F) (B.leviEmbedding F ℓ)) ∧
          LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (B.leviEmbedding F ℓ)) =
            (∏ i, LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (ℓ i))) *
              ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
                LocalField.residueNormalizedAbsoluteValue F
                    (ℓ j : Matrix (Fin (B.size j)) (Fin (B.size j)) F).det ^ B.size i /
                  LocalField.residueNormalizedAbsoluteValue F
                    (ℓ i : Matrix (Fin (B.size i)) (Fin (B.size i)) F).det ^ B.size j ∧
          (∀ i j, i < j → k j ≤ k i) ∧
          ∀ i, GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i) ∈ Ω B i ∧
            IsRegularSemisimple (GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i)) ∧
            weylDiscriminant (GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i)) =
              weylDiscriminant (ℓ i)

/-- Slope reduction holds. -/
theorem slopeReduction : SlopeReductionStatement.{u} := by
  intro F _ _ _ _ ϖ hϖ m
  exact exists_slope_reduction ϖ hϖ m

end Langlands.Jacquet
