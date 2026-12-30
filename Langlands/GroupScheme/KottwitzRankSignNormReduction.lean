import Langlands.GroupScheme.KottwitzNormWeil
import Langlands.GroupScheme.KottwitzWeilDeterminant
import Langlands.GroupScheme.KottwitzLocalSymbol
import Langlands.GroupScheme.KillingDiagonal
import Langlands.Stabilization.TwistedElliptic.OrbitalSignExistence

/-! # The local rank sign from stable isometry with binary norm forms -/

noncomputable section
open AlgebraicGeometry
universe u
namespace Langlands.GroupScheme
namespace KottwitzHilbert
open Theta HarmonicAnalysis

variable {K : Type u} [Field K] [TopologicalSpace K]
  {L : Type} [Field L] [TopologicalSpace L] {n k : ℕ}

private def coordinates (e : K ≃+* L) (he : Continuous e) (hi : Continuous e.symm) :
    (Fin n → K) ≃ₜ+ (Fin n → L) where
  toFun x := e ∘ x
  invFun x := e.symm ∘ x
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' x y := by ext; simp
  continuous_toFun := continuous_pi fun i => he.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => hi.comp (continuous_apply i)

private def weights (e : K ≃+* L) (a : Fin n → K) : Fin n → Lˣ :=
  fun i => Units.map e.toMonoidHom (coefficient (a i))

private def diagonalCharacter (ψ : UnitaryAdditiveCharacter L) (a : Fin n → Lˣ)
    (x : Fin n → L) : ℂ := ψ.complex (∑ i, (a i : L) * x i ^ 2)

private lemma pull_filled (e : K ≃+* L) (he : Continuous e) (hi : Continuous e.symm)
    (ψ : UnitaryAdditiveCharacter L) (a : Fin n → K) :
    (fun x => (pullCharacter ψ e.toAddMonoidHom he e.surjective).complex (filled a x)) =
      fun x => diagonalCharacter ψ (weights e a) (coordinates e he hi x) := by
  funext x
  change ψ.complex (e (filled a x)) = ψ.complex (∑ i, e (coefficient (a i) : K) * e (x i) ^ 2)
  simp only [filled, map_sum, map_mul, map_pow]

variable [ValuativeRel L] [IsNonarchimedeanLocalField L] [CharZero L]

omit [TopologicalSpace K] in
private lemma hasse_weights (e : K ≃+* L) (a : Fin n → K) :
    hasse normSign a = diagonalHasseInvariant (weights e a) := by
  unfold hasse diagonalHasseInvariant
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  rw [normSign_equiv e, normSign_eq_hilbertSymbol]
  rfl

variable [ValuativeRel K] [IsNonarchimedeanLocalField K]

private lemma compare_small (e : K ≃+* L) (he : Continuous e) (hi : Continuous e.symm)
    {a b : Fin n → K} (h : NormStabilization k (filled a) (filled b)) :
    (∃ u : Lˣ, (∏ i, weights e a i) = (∏ i, weights e b i) * u ^ 2) ∧
      (-1 : ℤˣ) ^ k = hasse normSign a * hasse normSign b := by
  rw [hasse_weights e, hasse_weights e]
  apply compare_weil_diagonal
  intro ψ
  have : CompactOpenExhaustion (Fin n → K) := compactOpenExhaustion_of_finiteDimensional K _
  have : SecondCountableTopology (Fin n → K) := secondCountableTopology_of_finiteDimensional K _
  have : LocallyCompactSpace (Fin n → K) := locallyCompactSpace_of_finiteDimensional K _
  have : CompactOpenExhaustion (Fin n → L) := compactOpenExhaustion_of_finiteDimensional L _
  have : SecondCountableTopology (Fin n → L) := secondCountableTopology_of_finiteDimensional L _
  have : LocallyCompactSpace (Fin n → L) := locallyCompactSpace_of_finiteDimensional L _
  have ha : IsCharacterOfSecondDegree (diagonalCharacter ψ (weights e a)) :=
    isCharacterOfSecondDegree_diagonal ψ _
  have hb : IsCharacterOfSecondDegree (diagonalCharacter ψ (weights e b)) :=
    isCharacterOfSecondDegree_diagonal ψ _
  have H := h.weilIndex_eq (pullCharacter ψ e.toAddMonoidHom he e.surjective)
    (by rw [pull_filled e he hi]; exact ha.comp_addEquiv (coordinates e he hi))
    (by rw [pull_filled e he hi]; exact hb.comp_addEquiv (coordinates e he hi))
  rw [pull_filled e he hi, pull_filled e he hi,
    weilIndex_comp_addEquiv ha, weilIndex_comp_addEquiv hb] at H
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  exact H

/-- A stable comparison of filled diagonals determines both of their local invariants. -/
theorem NormStabilization.invariants [CharZero K] {a b : Fin n → K}
    (h : NormStabilization k (filled a) (filled b)) :
    (∃ u : Kˣ, (∏ i, coefficient (a i)) = (∏ i, coefficient (b i)) * u ^ 2) ∧
      (-1 : ℤˣ) ^ k = hasse normSign a * hasse normSign b := by
  let : Small.{0} K := LocalFieldTheory.smallLocalField K
  let : ValuativeRel (Shrink.{0} K) := LocalFieldTheory.shrinkLocalFieldValuativeRel K
  have : IsNonarchimedeanLocalField (Shrink.{0} K) :=
    LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField K
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv K).symm
  have : CharZero (Shrink.{0} K) := RingHom.charZero e.symm.toRingHom
  obtain ⟨⟨u, hu⟩, hs⟩ := compare_small e (Shrink.homeomorph K).continuous
    (Shrink.homeomorph K).symm.continuous h
  refine ⟨⟨Units.map e.symm.toMonoidHom u, ?_⟩, hs⟩
  have H (x : Kˣ) : Units.map e.symm.toMonoidHom (Units.map e.toMonoidHom x) = x :=
    Units.ext (e.symm_apply_apply _)
  simpa only [weights, map_mul, map_pow, map_prod, H] using congrArg (Units.map e.symm.toMonoidHom) hu

end KottwitzHilbert
open KottwitzHilbert

/-- Quasi-split groups use the same diagonal twice. In the remaining cases each
adjoined norm pair contributes a factor of minus one. -/
theorem kottwitzRankSignNormReduction : KottwitzRankSignNormReductionStatement.{u} := by
  intro H K _ _ _ _ _ G _ hG q _
  by_cases hq : IsQuasiSplit G
  · have := hG.smooth
    obtain ⟨e⟩ := q.nonempty_iso_of_quasiSplit hq
    obtain ⟨n, a, ha⟩ := exists_killingDiagonal G
    refine ⟨n, n, a, a, ha.of_iso e.symm, ha, ⟨1, by simp⟩, ?_⟩
    rw [kottwitzRankSign_of_quasiSplit q hq, Int.units_mul_self]
  obtain ⟨n, k, a, b, ha, hb, ⟨z, hz⟩, h⟩ := H G hG hq q
  obtain ⟨hd, hs⟩ := h.invariants
  refine ⟨n, n, a, b, ha, hb, hd, ?_⟩
  rw [kottwitzRankSign, hz, zpow_add, zpow_natCast, zpow_mul, zpow_ofNat, pow_two,
    Int.units_mul_self, one_zpow, mul_one, hs]

end Langlands.GroupScheme
