import Langlands.GroupScheme.KottwitzRankSignHilbertStatement
import Langlands.GroupScheme.KillingPositiveIndexTransport
import Langlands.GroupScheme.Lie.ScalarExtensionBracket
import Langlands.GroupScheme.Lie.FiniteDimensional
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Killing diagonals, extension of scalars and the positive index -/

noncomputable section
open AlgebraicGeometry CategoryTheory Finset Module
open scoped TensorProduct

universe u
namespace Langlands.GroupScheme

section Diagonal

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
  (φ : K →+* ℝ) {B : LinearMap.BilinForm K V} (e : Basis (Fin n) K V)
  (ho : B.IsOrthoᵢ e) {a : Fin n → K} (ha : ∀ i, B (e i) (e i) = a i)

include ho ha

private theorem diagonal_eval (x : V) :
    φ (B x x) = ∑ i, φ (e.repr x i) ^ 2 * φ (a i) := by
  have h : B x x = ∑ i, e.repr x i ^ 2 * a i := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    apply sum_congr rfl
    intro i hi
    rw [sum_eq_single i]
    · rw [ha, sq, mul_assoc]
    · intro j _ hj
      simp [show B (e j) (e i) = 0 from ho hj]
    · simp
  simp [h]

/-- For a diagonal form, possibly singular, the positive index counts exactly the
positive diagonal coefficients. -/
theorem positiveInertiaIndex_of_diagonal :
    positiveInertiaIndex φ B = (univ.filter fun i => 0 < φ (a i)).card := by
  let s := univ.filter fun i => 0 < φ (a i)
  have hs (i) : i ∈ s ↔ 0 < φ (a i) := by simp [s]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨Submodule.span K (e '' (s : Set (Fin n))), ?_, ?_⟩
    · rw [← Set.range_domRestrict]
      exact (finrank_span_eq_card (e.linearIndependent.comp (fun i : s => i.val)
        Subtype.val_injective)).trans (Fintype.card_coe s)
    intro x hx hne
    have hx' := e.mem_span_image.mp hx
    have hpos (i) (hi : e.repr x i ≠ 0) : 0 < φ (e.repr x i) ^ 2 * φ (a i) :=
      mul_pos (sq_pos_of_ne_zero ((map_ne_zero_iff φ φ.injective).mpr hi))
        ((hs i).mp (hx' (Finsupp.mem_support_iff.mpr hi)))
    rw [diagonal_eval φ e ho ha]
    apply sum_pos'
    · intro i _
      by_cases hi : e.repr x i = 0
      · simp [hi]
      exact (hpos i hi).le
    · have hex : ∃ i, e.repr x i ≠ 0 := by
        by_contra! h
        apply hne
        apply e.repr.injective
        ext i
        simp [h]
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, mem_univ i, hpos i hi⟩
  · rintro _ ⟨W, rfl, hW⟩
    let f : W →ₗ[K] (s → K) := LinearMap.pi fun i => (e.coord i.val).comp W.subtype
    have hf : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro x h
      by_contra hx
      have hp := hW x x.property (fun h0 => hx (Subtype.ext h0))
      rw [diagonal_eval φ e ho ha] at hp
      refine hp.not_ge (sum_nonpos fun i _ => ?_)
      by_cases hi : i ∈ s
      · have hi0 : e.repr x.val i = 0 := congrFun h ⟨i, hi⟩
        simp [hi0]
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp (mt (hs i).mpr hi))
    simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hf

end Diagonal

open scoped Lie.FieldLie

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {n : ℕ} {a : Fin n → k}

theorem IsKillingDiagonal.index (h : IsKillingDiagonal G a) (φ : k →+* ℝ) :
    killingPositiveIndex G k φ = (univ.filter fun i => 0 < φ (a i)).card := by
  obtain ⟨e, ho, he⟩ := h
  exact positiveInertiaIndex_of_diagonal φ e ho he

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem IsKillingDiagonal.of_iso (h : IsKillingDiagonal G a) (f : G ≅ H) :
    IsKillingDiagonal H a := by
  obtain ⟨e, ho, he⟩ := h
  let E := lieKernelLieEquivOfIso f k
  refine ⟨e.map E.toLinearEquiv, ?_, ?_⟩
  · intro i j hij
    exact (LieAlgebra.killingForm_of_equiv_apply E (e i) (e j)).trans (ho hij)
  · intro i
    exact (LieAlgebra.killingForm_of_equiv_apply E (e i) (e i)).trans (he i)

variable [LocallyOfFiniteType G.X.hom]

theorem exists_killingDiagonal [CharZero k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    ∃ (n : ℕ) (a : Fin n → k), IsKillingDiagonal G a := by
  let V := Additive (lieKernel G k)
  let : Invertible (2 : k) := invertibleOfNonzero (by norm_num)
  obtain ⟨e, ho⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LieModule.traceForm_isSymm k V V)
  exact ⟨_, fun i => killingForm k V (e i) (e i), e, ho, fun _ => rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem IsKillingDiagonal.baseChange (h : IsKillingDiagonal G a) (K : Type u)
    [Field K] [Algebra k K] [IsAffineHom (baseChangeField G K).X.hom] :
    IsKillingDiagonal (baseChangeField G K) (algebraMap k K ∘ a) := by
  obtain ⟨e, ho, he⟩ := h
  let V := Additive (lieKernel G k)
  let E := (Lie.kernelScalarExtensionLieEquiv G K).trans (Lie.kernelBaseChangeLieEquiv k K G).symm
  let b := (e.baseChange K).map E.toLinearEquiv
  have hb (i j : Fin n) : killingForm K (Additive (lieKernel (baseChangeField G K) K)) (b i) (b j) =
      algebraMap k K (killingForm k V (e i) (e j)) := by
    rw [show b i = E (1 ⊗ₜ[k] e i) by simp [b], show b j = E (1 ⊗ₜ[k] e j) by simp [b],
      LieAlgebra.killingForm_of_equiv_apply]
    simp [killingForm, V, Algebra.algebraMap_eq_smul_one]
  refine ⟨b, ?_, ?_⟩
  · intro i j hij
    exact (hb i j).trans ((congrArg (algebraMap k K) (ho hij)).trans (map_zero _))
  · intro i
    exact (hb i i).trans (congrArg (algebraMap k K) (he i))

end Langlands.GroupScheme
