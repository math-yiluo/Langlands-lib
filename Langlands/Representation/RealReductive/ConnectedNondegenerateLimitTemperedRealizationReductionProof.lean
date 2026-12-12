import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitTemperedRealizationStatement
import Langlands.Representation.RealReductive.DiscreteSeriesTemperedPairing
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-!
# Proof of `ConnectedNondegenerateLimitTemperedRealizationReductionStatement`

Two unitary Hilbert representations of a linear real reductive group, the first irreducible
and admissible, whose Harish-Chandra modules are isomorphic are unitarily equivalent
(`exists_linearIsometryEquiv_of_harishChandraEquiv`). Applied to a unitary limit of discrete
series `δ` with nondegenerate data and to the irreducible unitary tempered `δ₀` of
`ConnectedNondegenerateLimitTemperedRealizationStatement`, this carries temperedness from `δ₀`
to `δ`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w₁ w₂

section Equivalence

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- **Unitary representations with isomorphic Harish-Chandra modules are unitarily
equivalent** (Wallach 1988, Theorem 3.4.11, printed pp. 85–86). Let `π` be unitary,
irreducible and admissible, `τ` unitary, and `S` a linear isomorphism of their Harish-Chandra
spaces intertwining the canonical actions of `K` and of `𝔤_ℂ`. By Schur's lemma for invariant
forms the inner product of `τ`, carried back by `S`, is a positive multiple `c` of that of `π`;
then `(τ, c^{-1/2} S)` and `(π, id)` are unitary globalizations of the same module with the
same form, and uniqueness of unitary globalizations gives the equivalence. -/
theorem exists_linearIsometryEquiv_of_harishChandraEquiv {π : HilbertRepresentation.{v, w₁} G}
    {τ : HilbertRepresentation.{v, w₂} G} (hUπ : π.IsUnitary) (hUτ : τ.IsUnitary)
    (hadmπ : Archimedean.IsAdmissible π.action R.maximalCompact) (hirrπ : π.IsIrreducible)
    (S : harishChandraSpace R π.toFrechet ≃ₗ[ℂ] harishChandraSpace R τ.toFrechet)
    (hSK : ∀ (k : R.maximalCompact) (x : harishChandraSpace R π.toFrechet),
      S (harishChandraKAction R π.toFrechet k x) = harishChandraKAction R τ.toFrechet k (S x))
    (hSL : ∀ (X : R.complexLieAlgebra) (x : harishChandraSpace R π.toFrechet),
      S (harishChandraLieAction R π.toFrechet X x) =
        harishChandraLieAction R τ.toFrechet X (S x)) :
    ∃ U : π.Space ≃ₗᵢ[ℂ] τ.Space, ∀ (g : G) (y : π.Space), U (π.action g y) = τ.action g (U y) := by
  have hπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hτ := isHarishChandraModuleOf_harishChandra R τ.toFrechet
  have hGKπ := isIrreducibleGKModule_of_isHarishChandraModuleOf hadmπ hirrπ hπ
  have hAπ := isAdmissibleGKModule_of_isHarishChandraModuleOf hadmπ hπ
  let b₁ := hilbertForm hUπ hπ.1
  let b₂ := hilbertForm hUτ hτ.1
  let s : Set R.complexLieAlgebra := Set.range fun Y : R.lieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Y
  have hs : Submodule.span ℂ s = ⊤ := span_range_one_tmul_eq_top R
  obtain ⟨c, hc, hform⟩ := Archimedean.InvariantPairing.exists_pos_form_eq_of_intertwiner b₁ b₂ hGKπ hAπ
    hπ.2.2.1 hπ.2.2.2.1 s hs (by rintro _ ⟨Y, rfl⟩; exact hilbertForm_skew hUπ hπ Y)
    (by rintro _ ⟨Y, rfl⟩; exact hilbertForm_skew hUτ hτ Y) S.toLinearMap hSK
    (fun X _ y => hSL X y) S.injective
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by
    rw [ha, Complex.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_pos.2 hc).ne'
  have ha2 : (c : ℂ) * (starRingEnd ℂ a * a) = 1 := by
    rw [ha, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hc.le, mul_inv_cancel₀ hc.ne', Complex.ofReal_one]
  let e₂ : harishChandraSpace R π.toFrechet ≃ₗ[ℂ] harishChandraSpace R τ.toFrechet :=
    (LinearEquiv.smulOfNeZero ℂ _ a ha0).trans S
  have he₂ : ∀ y, e₂ y = S (a • y) := fun y => rfl
  have h₁ : IsUnitaryGlobalization' R (harishChandraKAction R π.toFrechet)
      (harishChandraLieAction R π.toFrechet) b₁ π (LinearEquiv.refl ℂ _) :=
    ⟨hUπ, fun k y => hπ.1 k y, fun Y y => hπ.2.1 Y y, fun y y' => rfl⟩
  have h₂ : IsUnitaryGlobalization' R (harishChandraKAction R π.toFrechet)
      (harishChandraLieAction R π.toFrechet) b₁ τ e₂ := by
    refine ⟨hUτ, fun k y => ?_, fun Y y => ?_, fun y y' => ?_⟩
    · rw [he₂, he₂, ← map_smul, hSK]
      exact hτ.1 k _
    · rw [he₂, he₂, ← map_smul, hSL]
      exact hτ.2.1 Y _
    · rw [he₂, he₂]
      change b₂.inner (S (a • y)) (S (a • y')) = b₁.inner y y'
      refine (hform (a • y) (a • y')).trans ?_
      change (c : ℂ) * ⟪hcSubtype R π (a • y), hcSubtype R π (a • y')⟫_ℂ =
        ⟪hcSubtype R π y, hcSubtype R π y'⟫_ℂ
      rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
      linear_combination (⟪hcSubtype R π y, hcSubtype R π y'⟫_ℂ) * ha2
  obtain ⟨U, hU, -⟩ := exists_linearIsometryEquiv_of_isUnitaryGlobalization' R
    unitaryGlobalization.{u, v, max w₁ w₂} hπ.2.2 hAπ
    (isFinitelyGeneratedGKModule_of_isIrreducibleGKModule hGKπ) (hilbertForm_skew hUπ hπ) h₁ h₂
  exact ⟨U, hU⟩

end Equivalence

/-- **Reduction of the connected case to tempered realizations.** Let `δ` be a unitary limit of
discrete series with nondegenerate data of a connected group. The realization statement gives
an irreducible unitary tempered `δ₀` whose Harish-Chandra module is isomorphic to that of `δ`;
`δ₀` is admissible (`isAdmissible_of_isIrreducible_isUnitary`), so `δ₀` and `δ` are unitarily
equivalent (`exists_linearIsometryEquiv_of_harishChandraEquiv`), and temperedness passes along
the equivalence (`IsTempered.of_linearIsometryEquiv`). -/
theorem connectedNondegenerateLimitTemperedRealizationReduction :
    ConnectedNondegenerateLimitTemperedRealizationReductionStatement.{u, v, w} := by
  intro hreal 𝔸 _ _ _ _ _ G _ _ _ _ R _ _ μ _ 𝔥 lam Δ δ hlim hnd hU
  obtain ⟨δ₀, hirr₀, hU₀, htemp₀, S₀, hSK, hSL⟩ := hreal 𝔸 G R μ 𝔥 lam Δ δ hlim hnd
  have hadm₀ := R.isAdmissible_of_isIrreducible_isUnitary δ₀ hirr₀ hU₀
  let S : harishChandraSpace R δ.toFrechet ≃ₗ[ℂ] harishChandraSpace R δ₀.toFrechet := S₀
  have hSK' : ∀ (k : R.maximalCompact) (x : harishChandraSpace R δ₀.toFrechet),
      S.symm (harishChandraKAction R δ₀.toFrechet k x) =
        harishChandraKAction R δ.toFrechet k (S.symm x) := by
    intro k x
    apply S.injective
    have h : S (harishChandraKAction R δ.toFrechet k (S.symm x)) =
        harishChandraKAction R δ₀.toFrechet k (S (S.symm x)) := hSK k (S.symm x)
    rw [S.apply_symm_apply, h, S.apply_symm_apply]
  have hSL' : ∀ (X : R.complexLieAlgebra) (x : harishChandraSpace R δ₀.toFrechet),
      S.symm (harishChandraLieAction R δ₀.toFrechet X x) =
        harishChandraLieAction R δ.toFrechet X (S.symm x) := by
    intro X x
    apply S.injective
    have h : S (harishChandraLieAction R δ.toFrechet X (S.symm x)) =
        harishChandraLieAction R δ₀.toFrechet X (S (S.symm x)) := hSL X (S.symm x)
    rw [S.apply_symm_apply, h, S.apply_symm_apply]
  obtain ⟨U, hU'⟩ := exists_linearIsometryEquiv_of_harishChandraEquiv R hU₀ hU hadm₀ hirr₀
    S.symm hSK' hSL'
  exact htemp₀.of_linearIsometryEquiv U hU'

end Langlands.RealReductive
