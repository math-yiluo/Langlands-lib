import Langlands.GroupScheme.KillingDiagonalIsometry
import Langlands.GroupScheme.KottwitzLocalSymbol
import Langlands.Theta.WeilIndex.Invariants

/-! # Hasse invariance and the determinant correction for local Killing diagonals -/

noncomputable section
open CategoryTheory AlgebraicGeometry Module QuadraticMap
open scoped Classical

namespace Langlands.GroupScheme.KottwitzHilbert
open Theta LocalClassField

variable {K : Type*} [Field K] {L : Type} [Field L] {m n : ℕ}

private def conjugate (e : K ≃+* L) (T : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    (Fin n → L) ≃ₗ[L] (Fin n → L) where
  toFun x := e ∘ T (e.symm ∘ x)
  invFun x := e ∘ T.symm (e.symm ∘ x)
  left_inv x := by simp [Function.comp_def]
  right_inv x := by simp [Function.comp_def]
  map_add' x y := by
    have h : e.symm ∘ (x + y) = (e.symm ∘ x) + (e.symm ∘ y) := by
      ext i; simp
    rw [h, map_add]
    ext i; simp
  map_smul' c x := by
    have h : e.symm ∘ (c • x) = e.symm c • (e.symm ∘ x) := by
      ext i; simp
    rw [h, map_smul]
    ext i; simp

private def transport (e : K ≃+* L) (a : Fin n → K) : Fin n → Lˣ :=
  fun i => Units.map e.toMonoidHom (coefficient (a i))

private lemma transported_isometry (e : K ≃+* L) {a b : Fin n → K}
    (T : (Fin n → K) ≃ₗ[K] (Fin n → K))
    (hT : ∀ x, (∑ i, (coefficient (b i) : K) * T x i ^ 2) =
      ∑ i, (coefficient (a i) : K) * x i ^ 2) :
    Nonempty ((weightedSumSquares L (transport e a)).IsometryEquiv
      (weightedSumSquares L (transport e b))) := by
  refine ⟨{ toLinearEquiv := conjugate e T, map_app' := ?_ }⟩
  intro x
  rw [weightedSumSquares_units_apply, weightedSumSquares_units_apply]
  change (∑ i, e (coefficient (b i) : K) * (e (T (e.symm ∘ x) i)) ^ 2) =
    ∑ i, e (coefficient (a i) : K) * x i ^ 2
  simpa only [map_sum, map_mul, map_pow, Function.comp_apply, RingEquiv.apply_symm_apply]
    using congrArg e (hT (e.symm ∘ x))

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]

private lemma hasse_transport (e : K ≃+* L) (a : Fin n → K) :
    hasse normSign a = diagonalHasseInvariant (transport e a) := by
  unfold hasse diagonalHasseInvariant
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  rw [normSign_equiv e, normSign_eq_hilbertSymbol]
  rfl

/-- The Hasse sign and the determinant square class are unchanged by a change of
orthogonal basis, even if the Killing form has a radical. The square class is
compared after transport to a small model of the ground field. -/
private lemma invariants (e : K ≃+* L)
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    {a : Fin m → K} {b : Fin n → K} (ha : IsKillingDiagonal G a) (hb : IsKillingDiagonal G b) :
    hasse normSign a = hasse normSign b ∧
    ∃ u : Lˣ, (∏ i, transport e a i) = (∏ i, transport e b i) * u ^ 2 := by
  obtain ⟨A, hA, heA⟩ := ha
  obtain ⟨B, hB, heB⟩ := hb
  have hmn : m = n := by
    simpa only [Fintype.card_fin] using
      ((finrank_eq_card_basis A).symm.trans (finrank_eq_card_basis B))
  subst n
  obtain ⟨T, hT⟩ := filled_diagonal_isometry A hA heA B hB heB
  obtain ⟨U⟩ := transported_isometry e T hT
  refine ⟨?_, exists_prod_eq_prod_mul_sq U⟩
  rw [hasse_transport e, hasse_transport e,
    diagonalHasseInvariant_eq_hasseInvariant _ U,
    diagonalHasseInvariant_eq_hasseInvariant _
      (QuadraticMap.IsometryEquiv.refl (weightedSumSquares L (transport e a)))]

private lemma correction (A : Fin m → Lˣ) (B : Fin n → Lˣ) (u : Lˣ)
    (h : (∏ i, A i) = (∏ j, B j) * u ^ 2) :
    (∏ i, ∏ j, hilbertSymbol L (A i) (B j)) * (∏ j, hilbertSymbol L (B j) (B j)) = 1 := by
  have h₁ : (∏ i, ∏ j, hilbertSymbol L (A i) (B j)) =
      hilbertSymbol L (∏ i, A i) (∏ j, B j) := by
    rw [hilbertSymbol_prod_left]
    simp only [map_prod]
  have h₂ : (∏ j, hilbertSymbol L (B j) (B j)) =
      hilbertSymbol L (∏ j, B j) (∏ j, B j) := by
    simp only [hilbertSymbol_self, hilbertSymbol_prod_left]
  rw [h₁, h₂, h, hilbertSymbol_mul_sq_left, hilbertSymbol_mul_self]

private lemma relative_transport (e : K ≃+* L) (a : Fin m → K) (b : Fin n → K)
    (u : Lˣ) (h : (∏ i, transport e a i) = (∏ j, transport e b j) * u ^ 2) :
    relative normSign a b = hasse normSign a * hasse normSign b := by
  have h₁ : (∏ i, ∏ j, normSign (coefficient (a i)) (coefficient (b j))) =
      ∏ i, ∏ j, hilbertSymbol L (transport e a i) (transport e b j) := by
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    exact (normSign_equiv e _ _).trans (normSign_eq_hilbertSymbol _ _)
  have h₂ : (∏ j, normSign (coefficient (b j)) (coefficient (b j))) =
      ∏ j, hilbertSymbol L (transport e b j) (transport e b j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (normSign_equiv e _ _).trans (normSign_eq_hilbertSymbol _ _)
  rw [relative, mul_assoc (hasse _ _ * hasse _ _), h₁, h₂, correction _ _ u h, mul_one]

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]

/-- A single pair of diagonals with equal determinant classes computes the corrected
relative sign on every pair of Killing diagonals for these two groups. -/
theorem relative_eq_of_diagonals
    {Q G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom Q.X.hom] [IsAffineHom G.X.hom]
    {r s : ℕ} {a : Fin m → K} {b : Fin n → K} {c : Fin r → K} {d : Fin s → K}
    (ha : IsKillingDiagonal Q a) (hb : IsKillingDiagonal G b)
    (hc : IsKillingDiagonal Q c) (hd : IsKillingDiagonal G d)
    (u : Kˣ) (hu : (∏ i, coefficient (c i)) = (∏ j, coefficient (d j)) * u ^ 2) :
    relative normSign a b = hasse normSign c * hasse normSign d := by
  let : Small.{0} K := LocalFieldTheory.smallLocalField K
  let : ValuativeRel (Shrink.{0} K) := LocalFieldTheory.shrinkLocalFieldValuativeRel K
  have : IsNonarchimedeanLocalField (Shrink.{0} K) :=
    LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField K
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv K).symm
  have : CharZero (Shrink.{0} K) := RingHom.charZero e.symm.toRingHom
  obtain ⟨hac, v, hv⟩ := invariants e ha hc
  obtain ⟨hdb, w, hw⟩ := invariants e hd hb
  have ht : (∏ i, transport e c i) = (∏ j, transport e d j) * (Units.map e.toMonoidHom u) ^ 2 := by
    simpa only [transport, map_prod, map_mul, map_pow] using congrArg (Units.map e.toMonoidHom) hu
  have h : (∏ i, transport e a i) = (∏ j, transport e b j) *
      (w * Units.map e.toMonoidHom u * v) ^ 2 := by
    rw [hv, ht, hw, mul_pow, mul_pow]
    ac_rfl
  rw [relative_transport e a b _ h, hac, hdb]

end Langlands.GroupScheme.KottwitzHilbert
