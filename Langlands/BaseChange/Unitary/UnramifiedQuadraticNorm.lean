import Langlands.BaseChange.Unitary.FrobeniusCompletionTopology
import Langlands.ClassFieldTheory.Local.LocalUnramifiedNorm
import Mathlib.RingTheory.Norm.Transitivity

/-! # Norms from an unramified quadratic extension of local fields

Let `B` be a nonarchimedean local field of characteristic zero with a continuous field
automorphism `c` whose fixed field `K` has index two in `B` and contains an element of
normalized order one (`IsUnramifiedQuadratic`). Then the norm `N_{B/K}(y)` is `y · c(y)`,
and a nonzero element of `K` is of the form `y · c(y)` exactly when its normalized order in
`B` is even. This is local class field theory for the unramified quadratic extension
`B / K`: the units of `K` are norms, and the order of `y · c(y)` is twice that of `y`. -/

noncomputable section

set_option autoImplicit false

open ValuativeRel Langlands.ClassFieldTheory.Local Langlands.LocalClassField
open scoped WithZero

namespace Langlands.BaseChange.Unitary

section Galois

variable {B : Type*} [Field B] (c : B ≃+* B)

/-- A field automorphism as an automorphism over its fixed field. -/
def fixedFieldAlgEquiv : B ≃ₐ[fixedField c] B :=
  { c with commutes' := fun r => r.property }

theorem fixedFieldAlgEquiv_apply (x : B) : fixedFieldAlgEquiv c x = c x := rfl

variable [CharZero B]

/-- Over the fixed field of a field automorphism of index two, the norm is `y · c(y)`. -/
theorem algebraMap_norm_fixedField (h2 : Module.finrank (fixedField c) B = 2) (y : B) :
    algebraMap (fixedField c) B (Algebra.norm (fixedField c) y) = y * c y := by
  classical
  let K := fixedField c
  have : Algebra.IsQuadraticExtension K B := { finrank_eq_two' := h2 }
  have : FiniteDimensional K B := Module.finite_of_finrank_eq_succ h2
  have hne : (1 : B ≃ₐ[K] B) ≠ fixedFieldAlgEquiv c := by
    intro h
    have hsurj : Function.Surjective (algebraMap K B) := fun x =>
      ⟨⟨x, (congrArg (fun σ : B ≃ₐ[K] B => σ x) h).symm⟩, rfl⟩
    have e := LinearEquiv.ofBijective (Algebra.linearMap K B)
      ⟨(algebraMap K B).injective, hsurj⟩
    have hrank := e.finrank_eq
    rw [Module.finrank_self, h2] at hrank
    exact absurd hrank (by norm_num)
  have huniv : (Finset.univ : Finset (B ≃ₐ[K] B)) = {1, fixedFieldAlgEquiv c} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h2,
      Finset.card_pair hne]
  rw [Algebra.norm_eq_prod_automorphisms, huniv, Finset.prod_pair hne]
  rfl

end Galois

section Local

variable {B : Type*} [Field B] [TopologicalSpace B] [ValuativeRel B]
  [IsNonarchimedeanLocalField B] (c : B ≃+* B)

/-- A homeomorphic automorphism preserves the normalized valuation. -/
theorem discreteValuation_conj (hc : Continuous c) (hc' : Continuous c.symm) (x : B) :
    (LocalFieldData.ofInstances B).discreteValuation (c x) =
      (LocalFieldData.ofInstances B).discreteValuation x :=
  LocalField.normalizedMultiplicativeValuation_map c hc hc' x

/-- For an unramified quadratic extension `B / K` given by `c`, a nonzero element of `K` is
of the form `y · c(y)` if and only if its normalized order is even. -/
theorem exists_mul_conj_eq_iff_even_ord [CharZero B] (hc : Continuous c) (hc' : Continuous c.symm)
    (hu : IsUnramifiedQuadratic (LocalFieldData.ofInstances B) c) {x : B} (hx : c x = x)
    (hx0 : x ≠ 0) :
    (∃ y : B, y * c y = x) ↔ Even ((LocalFieldData.ofInstances B).ord x) := by
  let v := (LocalFieldData.ofInstances B).discreteValuation
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := by
      rintro rfl
      simp at hx0
    have hvy : v y ≠ 0 := v.ne_zero_iff.mpr hy
    refine ⟨-WithZero.log (v y), ?_⟩
    change -WithZero.log (v (y * c y)) = _
    rw [map_mul, discreteValuation_conj c hc hc', WithZero.log_mul hvy hvy]
    ring
  · intro hev
    obtain ⟨h2, π, hπ⟩ := hu
    let K := fixedField c
    let T := fixedFieldLocalData c hc ⟨π, hπ⟩
    let _ : TopologicalSpace K := T.topology
    let _ : ValuativeRel K := T.valuativeRel
    let _ : IsNonarchimedeanLocalField K := T.localField
    have hvK (a : K) : (LocalFieldData.ofInstances K).discreteValuation a = v a :=
      congrArg (fun w : Valuation K ℤᵐ⁰ => w a)
        (fixedFieldLocalData_discreteValuation c hc ⟨π, hπ⟩)
    have : FiniteDimensional K B := Module.finite_of_finrank_eq_succ h2
    have hcont : Continuous (algebraMap K B) :=
      (fixedFieldLocalData_isEmbedding c hc ⟨π, hπ⟩).continuous
    have := discreteValuation_compatible B
    have := discreteValuation_compatible K
    have : ValuativeExtension K B := ⟨fun a b => by
      rw [Valuation.Compatible.vle_iff_le (v := (LocalFieldData.ofInstances B).discreteValuation),
        Valuation.Compatible.vle_iff_le (v := (LocalFieldData.ofInstances K).discreteValuation),
        hvK, hvK]
      rfl⟩
    have he : localRamificationFactor K B = 1 := by
      have h1 : normalizedUnitOrder B (.ofMul (Units.map (algebraMap K B) (localUniformizer K))) =
          normalizedUnitOrder K (.ofMul (localUniformizer K)) := by
        change -WithZero.log (v ((localUniformizer K : K) : B)) =
          -WithZero.log ((LocalFieldData.ofInstances K).discreteValuation (localUniformizer K : K))
        rw [hvK]
      unfold localRamificationFactor
      rw [h1, normalizedUnitOrder_localUniformizer]
      rfl
    have hxK : x ∈ K := hx
    let a : Kˣ := Units.mk0 ⟨x, hxK⟩ fun h => hx0 (congrArg Subtype.val h)
    have hmem : a ∈ normSubgroup K B := by
      rw [mem_normSubgroup_iff_of_localUnramified K B hcont he a, h2]
      have hord : normalizedUnitOrder K (.ofMul a) = (LocalFieldData.ofInstances B).ord x := by
        change -WithZero.log ((LocalFieldData.ofInstances K).discreteValuation (a : K)) =
          -WithZero.log (v x)
        rw [hvK]
        rfl
      rw [hord]
      exact even_iff_two_dvd.mp hev
    obtain ⟨b, hb⟩ := hmem
    refine ⟨b, ?_⟩
    rw [← algebraMap_norm_fixedField c h2 (b : B)]
    exact congrArg (fun u : Kˣ => ((u : K) : B)) hb

end Local

end Langlands.BaseChange.Unitary
