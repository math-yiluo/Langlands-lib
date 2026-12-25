import Langlands.Endoscopy.Nonstandard.UnitRealizationSteps
import Langlands.Endoscopy.Weighted.PairedLocalMeasuresProof

/-! # The four steps give the characteristic-zero unit realization -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
  Weighted.RationalLie

attribute [local instance] pointTopology pointMeasurable
attribute [local instance high] Nonstandard.quotientMeasurable

section Cancel

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] {A B : DiagramPinned F K}
  {dg : AmbientHaar A} {dh : AmbientHaar B} {X : ToralPoint A.datum K} {Y : ToralPoint B.datum K}

/-- If all discriminant factors and all positive masses agree and are
positive and finite, equal positive sums give equal stable sums. -/
theorem sum_eq_of_positiveSum_eq (D : StableFamily dg X) (E : StableFamily dh Y)
    (f : LieTest A) (h : LieTest B) (i₀ : Fin D.n) (k₀ : Fin E.n)
    (H : ∀ i k, 0 < lieDiscriminantFactor F (D.point i) ∧
      lieDiscriminantFactor F (E.point k) = lieDiscriminantFactor F (D.point i) ∧
      0 < (D.measures i).dt (positiveStabilizer A (D.point i)) ∧
      (D.measures i).dt (positiveStabilizer A (D.point i)) < ⊤ ∧
      (E.measures k).dt (positiveStabilizer B (E.point k)) =
        (D.measures i).dt (positiveStabilizer A (D.point i)))
    (he : positiveSum D f = positiveSum E h) : D.sum f = E.sum h := by
  set c : ℂ := (lieDiscriminantFactor F (D.point i₀) : ℂ) *
    (((D.measures i₀).dt (positiveStabilizer A (D.point i₀))).toNNReal : ℂ) with hc
  have hD (i : Fin D.n) : (lieDiscriminantFactor F (D.point i) : ℂ) *
      (((D.measures i).dt (positiveStabilizer A (D.point i))).toNNReal : ℂ) = c := by
    obtain ⟨-, h1, -, -, h2⟩ := H i k₀
    obtain ⟨-, h3, -, -, h4⟩ := H i₀ k₀
    rw [hc, ← h1, h3, ← h2, h4]
  have hE (k : Fin E.n) : (lieDiscriminantFactor F (E.point k) : ℂ) *
      (((E.measures k).dt (positiveStabilizer B (E.point k))).toNNReal : ℂ) = c := by
    obtain ⟨-, h1, -, -, h2⟩ := H i₀ k
    rw [hc, h1, h2]
  have hpD : positiveSum D f = c * D.sum f := by
    simp only [positiveSum, StableFamily.sum, Finset.mul_sum, hD]
  have hpE : positiveSum E h = c * E.sum h := by
    simp only [positiveSum, StableFamily.sum, Finset.mul_sum, hE]
  obtain ⟨hd, -, hm, ht, -⟩ := H i₀ k₀
  have hc0 : c ≠ 0 := by
    rw [hc]
    refine mul_ne_zero (by exact_mod_cast hd.ne') ?_
    have : ((D.measures i₀).dt (positiveStabilizer A (D.point i₀))).toNNReal ≠ 0 := by
      rw [Ne, ENNReal.toNNReal_eq_zero_iff, not_or]
      exact ⟨hm.ne', ht.ne⟩
    exact_mod_cast this
  rw [hpD, hpE] at he
  exact mul_left_cancel₀ hc0 he

end Cancel

/-- The four steps give the realization. -/
theorem unitRealizationReduction : UnitRealizationReductionStatement := by
  intro hBound hAction hFamily hPositive n
  obtain ⟨N₁, h₁⟩ := hBound n
  obtain ⟨N₂, h₂⟩ := hAction n
  obtain ⟨N₃, h₃⟩ := hFamily n
  obtain ⟨N₄, h₄⟩ := hPositive n
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A B T hA hB hp hb M₁ M₂ hM₁ hM₂ dg dh hdg hdh f h hf hh
  have p₁ : N₁ < ringChar (LocalField.ResidueField F) := by omega
  have p₂ : N₂ < ringChar (LocalField.ResidueField F) := by omega
  have p₃ : N₃ < ringChar (LocalField.ResidueField F) := by omega
  have p₄ : N₄ < ringChar (LocalField.ResidueField F) := by omega
  obtain ⟨h2, hw, hl, hg⟩ := h₁ T hA hB p₁ hb
  obtain ⟨Γ, _, _, ρ, M, π, φ, V, _, _, _, e, j, hM1, hM2, hΓ, hgA, hgB, he, hmaps, hpar, hj⟩ :=
    h₂ T hA hB p₂ hb M₁ M₂ hM₁ hM₂
  obtain ⟨U, hU, hUv⟩ :=
    h₃ A π M.levi₁ φ hM1 hA p₃ hΓ T.first T.chamber₁ hgA M₁ hM₁ dg hdg f hf e
  obtain ⟨W, hW, hWv⟩ := h₃ B π M.levi₂ φ hM2 hB p₃ hΓ T.second T.chamber₂ hgB M₂ hM₂ dh hdh h hh
    (e.trans (realPush T.j))
  have : CharZero (SeparableClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (SeparableClosure F)).injective
  have : Finite A.datum.datum.weylGroup := Langlands.Ngo.finite_weylGroup A.datum.datum
  have : Finite B.datum.datum.weylGroup := Langlands.Ngo.finite_weylGroup B.datum.datum
  have hu : ParameterUnits T.j (SeparableClosure F) :=
    ⟨DiagramCartanProof.toralUnits T.j _,
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')⟩
  obtain ⟨m, k, hmU, hmW, -, -, hpair⟩ := pairedLocalMeasures M U W hu j hg.1 (hmaps hu.1)
  refine ⟨h2, hw, hl, hg, Γ, inferInstance, inferInstance, ρ, M, π, V, inferInstance,
    inferInstance, inferInstance, e, U.withMeasures m, W.withMeasures k, hM1, hM2, hΓ,
    hmU.mpr hU, hmW.mpr hW, he, ?_⟩
  intro hI X hX hXA hXB D E hDE
  obtain ⟨b, hbX⟩ := hpar X hX hXA
  obtain ⟨a, -, hLa, hNa⟩ := (hpair b).positiveStable hg.1
  have hs := hI b (j b) (hpair b)
  have hD := hUv m b X hbX hXA D
  have hE := hWv k (j b) (T.toLeviTriple.lieMap X) (hj b X hbX) hXB E
  have key : positiveSum D f = positiveSum E h := by
    rw [← hD, ← hE, hLa, hNa, hs]
  obtain ⟨y, hy⟩ := hXA
  obtain ⟨i₀, -⟩ := D.reps.covers y hy
  obtain ⟨z, hz⟩ := hXB
  obtain ⟨k₀, -⟩ := E.reps.covers z hz
  exact sum_eq_of_positiveSum_eq D E f h i₀ k₀ (h₄ T hA hB p₄ hb dg dh X hX D E hDE) key

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
