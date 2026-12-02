import Langlands.Global.AdelicEisensteinConstantTermPartsPremises
import Langlands.Global.AdelicPolynomialOrbitContinuation
import Langlands.Global.AdelicStandardEisensteinContinuationInvariance
import Langlands.Global.AdelicWeakConstantTermComponentExtraction
import Langlands.Global.AdelicWeakConstantTermShiftContinuation

/-! # Exponents at a point of holomorphy from a regular expansion

This proves `PolynomialOrbitRegularContinuationStatement`, which abstracts the continuation of
exponents in Lapid 2011, (13), p. 322. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Analysis.Meromorphic
  Langlands.HarishChandraSchwartz ArthurTruncation StandardParabolicFamily

/-- The operators `∏_k (R(z_k) - z_k^{L_k λ + c_k})^{n + 1}` kill `Φ(λ)` on the regular region
and hence at `λ₀` by the identity theorem. A suitable `z` isolates a summand of `Φ(λ₀)` with
exponent `κ`. If `t` labels take the value `κ`, the summand vanishes for `t = 0` and has
polynomial degree at most `(n + 1) t - 1` for `t > 0`. -/
theorem polynomialOrbitRegularContinuation : PolynomialOrbitRegularContinuationStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν 𝓕 D J S Φ DΦ m n L c R₀ lam₀ hΦ hlam₀ hreg es h hsum hes
  let mu : Fin m → ComplexCharacterParameter F (𝓕.P S) := fun k => L k lam₀ + c k
  let : IsAffine (𝓕.P S).X.left := 𝓕.affineP S
  let : IsClosedImmersion (𝓕.p S).hom.hom.left := 𝓕.isClosedImmersion_p S
  let : CommGroup (𝓕.positiveSplitComponent S) := 𝓕.positiveSplitComponentCommGroup S
  have lift_val (a : 𝓕.positiveSplitComponent S) : (𝓕.splitLift (le_refl S) a).val = a.val :=
    (isClosedEmbedding_map F (𝓕.P S) G (𝓕.p S)).injective (𝓕.map_splitLift (le_refl S) a)
  -- The shift products vanish at `λ₀`.
  have hA : ∀ a : Fin m → 𝓕.positiveSplitComponent S,
      𝓕.splitShiftProduct S Finset.univ a
        (fun k => parameterPower F (𝓕.P S) (mu k) (a k).val) (fun _ => n + 1) (Φ lam₀) = 0 := by
    intro a
    let root k lam := parameterPower F (𝓕.P S) (L k lam + c k) (a k).val
    let Λ := ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
    let : FiniteDimensional ℂ Λ := (hΦ 1).1
    let chart := (Module.finBasis ℂ Λ).equivFun.symm
    have hJ : J.roots ⊆ simpleRelativeRoots i ν := fun _ h =>
      (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp J.property h)
    obtain ⟨lam₁, h₁⟩ := exists_isStandardRegularParameter hG hi hν D hJ R₀
    have hne : {w | IsStandardRegularParameter D J.roots R₀ (chart w)}.Nonempty :=
      ⟨chart.symm lam₁, by simpa only [Set.mem_ofPred_eq, LinearEquiv.apply_symm_apply] using h₁⟩
    have hroot (k : Fin m) (_ : k ∈ Finset.univ) :
        IsMeromorphicOn 𝓘(ℂ, Fin (Module.finrank ℂ Λ) → ℂ) (root k ∘ chart) (chart ⁻¹' DΦ) := by
      have hd := (hΦ 1).2 _ chart
      have he := isMeromorphicInCoordinatesOn_univ (f := root k) fun _ e =>
        differentiable_parameterPower_affine ((L k).comp e.toLinearMap) (c k) (a k).val
      exact (he.2 _ chart).restrict_domain hd.1 hd.2.1 (Set.subset_univ _)
    have hz := 𝓕.splitShiftProduct_eq_zero_of_meromorphic S
      (isOpen_setOf_isStandardRegularParameter hi D R₀ chart) hne Finset.univ a (fun _ => n + 1)
      (fun k => root k ∘ chart) hroot (Φ ∘ chart) (fun g => (hΦ g).2 _ chart)
      (fun w hw => by
        obtain ⟨e, he, hΦe⟩ := hreg (chart w) hw.1
        simp only [Function.comp_apply, splitShiftProduct, hΦe, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        apply 𝓕.shiftAlgHom_prod_eq_zero Finset.univ a (fun j => root j (chart w))
          (fun _ => n + 1) (Finset.mem_univ k)
        simpa only [lift_val] using 𝓕.shiftAlgHom_factor_eq_zero (le_refl S) (he k) (a k))
      (chart.symm lam₀) (by simpa using hlam₀)
    simpa only [Function.comp_apply, LinearEquiv.apply_symm_apply] using hz
  -- Isolate the difference factors for each exponent `κ`.
  let t (κ : ComplexCharacterParameter F (𝓕.P S)) :=
    (Finset.univ.filter fun k => mu k = κ).card
  have hsep : ∀ κ ∈ es, ∀ y : 𝓕.positiveSplitComponent S,
      (𝓕.unnormalizedExponentDifference S κ y.val ^ ((n + 1) * t κ)) (h κ) = 0 := by
    intro κ hκ y
    let good := Finset.univ.filter fun k => mu k = κ
    let bad := Finset.univ.filter fun k => mu k ≠ κ
    obtain ⟨b, hb⟩ := 𝓕.exists_positiveSplitComponent_parameterPower_ne S κ (bad.image mu) (by
      intro hmem
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_filter.mp hk).2 heq)
    let a k := if mu k = κ then y else b
    let root k := parameterPower F (𝓕.P S) (mu k) (a k).val
    let factor (k : Fin m) : MonoidAlgebra ℂ (𝓕.positiveSplitComponent S) :=
      (MonoidAlgebra.of ℂ _ (a k) - algebraMap ℂ _ (root k)) ^ (n + 1)
    let A := ∏ k, factor k
    have hsum' : ∑ κ' ∈ es, 𝓕.shiftAlgHom S A (h κ') = 0 := by
      rw [← map_sum, ← hsum]
      exact hA a
    have hkill := 𝓕.eq_zero_of_sum_eq_zero_of_hasUnnormalizedExponent S es
      (fun κ' => 𝓕.shiftAlgHom S A (h κ'))
      (fun κ' hκ' => HasUnnormalizedExponent.shiftAlgHom 𝓕 (le_refl S) (hes κ' hκ') A) hsum' κ hκ
    have hprod : (∏ k ∈ bad, factor k) * (∏ k ∈ good, factor k) = A :=
      Finset.prod_filter_not_mul_prod_filter Finset.univ (fun k => mu k = κ) factor
    let ψ := 𝓕.shiftAlgHom S (∏ k ∈ good, factor k) (h κ)
    have hc : 𝓕.shiftAlgHom S (∏ k ∈ bad, factor k) ψ = 0 := by
      dsimp only [ψ]
      rw [← Module.End.mul_apply, ← map_mul, hprod]
      exact hkill
    obtain ⟨d, hd⟩ := HasUnnormalizedExponent.shiftAlgHom 𝓕 (le_refl S) (hes κ hκ)
      (∏ k ∈ good, factor k)
    have hroot_ne (k : Fin m) (hk : k ∈ bad) :
        root k ≠ parameterPower F (𝓕.P S) κ (𝓕.splitLift (le_refl S) (a k)).val := by
      have hne : mu k ≠ κ := (Finset.mem_filter.mp hk).2
      have hak : a k = b := ite_eq_right hne
      change parameterPower F (𝓕.P S) (mu k) (a k).val ≠ _
      rw [lift_val, hak]
      exact hb (mu k) (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    have hψ : ψ = 0 :=
      𝓕.eq_zero_of_shiftAlgHom_prod_eq_zero (le_refl S) bad a root (fun _ => n + 1) hd hroot_ne hc
    have hgood : (∏ k ∈ good, factor k) =
        (MonoidAlgebra.of ℂ _ y - algebraMap ℂ _ (parameterPower F (𝓕.P S) κ y.val)) ^
          ((n + 1) * t κ) := by
      change _ = _ ^ ((n + 1) * good.card)
      rw [pow_mul, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun k hk => by
        have heq : mu k = κ := (Finset.mem_filter.mp hk).2
        have hak : a k = y := ite_eq_left heq
        dsimp only [factor, root]
        rw [hak, heq]
    change 𝓕.shiftAlgHom S (∏ k ∈ good, factor k) (h κ) = 0 at hψ
    rw [hgood, map_pow, map_sub, AlgHom.commutes,
      𝓕.shiftAlgHom_of_eq_leftFunctions (le_refl S) y, 𝓕.map_splitLift (le_refl S) y] at hψ
    exact hψ
  -- A summand vanishes if its exponent matches zero labels.
  have hzero : ∀ κ ∈ es, ¬ (∃ k, mu k = κ) → h κ = 0 := by
    intro κ hκ hnot
    have ht : t κ = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun k _ hk => hnot ⟨k, hk⟩)
    simpa only [ht, Nat.mul_zero, pow_zero, Module.End.one_apply] using hsep κ hκ 1
  -- The order of the difference bounds the polynomial degree.
  have hpos : ∀ κ, (∃ k, mu k = κ) → 0 < t κ := fun κ ⟨k, hk⟩ =>
    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have horbit : ∀ κ ∈ es, (∃ k, mu k = κ) →
      𝓕.HasPolynomialOrbit S κ ((n + 1) * t κ - 1) (h κ) := by
    intro κ hκ hex
    have hle : 1 ≤ (n + 1) * t κ := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.succ_ne_zero n) (hpos κ hex).ne')
    refine 𝓕.hasPolynomialOrbit_of_exponentDifference_pow_apply_eq_zero S (hes κ hκ) fun y => ?_
    rw [Nat.sub_add_cancel hle]
    exact hsep κ hκ y
  -- Reindex the summands whose exponents match a label.
  let es' := es.filter fun κ => ∃ k, mu k = κ
  let eqv := es'.equivFin
  refine ⟨es'.card, fun j => (eqv.symm j).val, fun j => (n + 1) * t (eqv.symm j).val - 1,
    fun j => h (eqv.symm j).val, ?_, ?_, ?_, ?_⟩
  · have hsum' : ∀ g : ComplexCharacterParameter F (𝓕.P S) → ℕ,
        ∑ j, g (eqv.symm j).val = ∑ κ ∈ es', g κ := fun g => by
      rw [Equiv.sum_comp eqv.symm (fun x => g x.val), Finset.sum_coe_sort es' g]
    have hcongr : ∀ j, (n + 1) * t (eqv.symm j).val - 1 + 1 = (n + 1) * t (eqv.symm j).val :=
      fun j => Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
        (Nat.succ_ne_zero n) (hpos _ (Finset.mem_filter.mp (eqv.symm j).2).2).ne'))
    simp only [hcongr]
    rw [hsum' fun κ => (n + 1) * t κ, ← Finset.mul_sum, mul_comm]
    refine Nat.mul_le_mul_right _ ?_
    exact ((Finset.sum_card_fiberwise_eq_card_filter Finset.univ es' mu).trans_le
      (Finset.card_filter_le _ _)).trans (by simp)
  · intro j
    have hj := Finset.mem_filter.mp (eqv.symm j).2
    exact horbit _ hj.1 hj.2
  · rw [hsum, ← Finset.sum_filter_of_ne (p := fun κ => ∃ k, mu k = κ)
      (fun κ hκ hne => by_contra fun hnot => hne (hzero κ hκ hnot))]
    rw [Equiv.sum_comp eqv.symm (fun x => h x.val), Finset.sum_coe_sort es' h]
  · intro j
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp (eqv.symm j).2).2
    exact ⟨k, hk.symm⟩

end Langlands.Global
