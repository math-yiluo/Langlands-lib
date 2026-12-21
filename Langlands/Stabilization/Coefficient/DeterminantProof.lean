import Langlands.Stabilization.Coefficient.Determinant
import Langlands.Stabilization.Coefficient.KappaProof

/-! # The determinant on the quotient by the fixed space -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.LocalDuality Multiplicative

universe u

/-- If `d = i ∘ p` and `p ∘ i` is invertible, `i` identifies its domain with
 the quotient by `ker d` and transports `p ∘ i` to the map induced by `d`. -/
private theorem quotient_factorization {K V S : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]
    (d : V →ₗ[K] V) (i : S →ₗ[K] V) (p : V →ₗ[K] S)
    (hd : d = i.comp p) (h : Function.Bijective (p.comp i))
    (hk : d.ker ≤ d.ker.comap d) :
    Function.Bijective (d.ker.mkQ.comp i) ∧
      LinearMap.det (d.ker.mapQ d.ker d hk) = LinearMap.det (p.comp i) := by
  subst d
  have hi : Function.Injective i := Function.Injective.of_comp h.1
  have he : Function.Bijective ((i.comp p).ker.mkQ.comp i) := by
    constructor
    · intro a b hab
      have hz := (Submodule.Quotient.eq (i.comp p).ker).mp hab
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
      exact h.1 (hi hz)
    · intro z
      obtain ⟨v, rfl⟩ := (i.comp p).ker.mkQ_surjective z
      obtain ⟨s, hs⟩ := h.2 (p v)
      refine ⟨s, (Submodule.Quotient.eq (i.comp p).ker).mpr ?_⟩
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact congrArg i hs
  refine ⟨he, ?_⟩
  let e := LinearEquiv.ofBijective _ he
  rw [← LinearMap.det_conj (p.comp i) e]
  congr 1
  apply LinearMap.ext
  intro z
  obtain ⟨s, rfl⟩ := e.surjective z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

private theorem moving_det_ne_zero (θ : X ≃ₗ[ℤ] X)
    (hθ : let d := θ.toLinearMap - 1; ∀ x, d (d x) = 0 → d x = 0) :
    LinearMap.det ((movingTwist θ).toLinearMap - 1) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  exact Submodule.disjoint_def.mp (movingLattice_disjoint_ker θ hθ) x.val x.property
    (LinearMap.mem_ker.mpr (congrArg (movingLattice θ).subtype hx))

private theorem quotient_over (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Algebra ℤ K] (θ : X ≃ₗ[ℤ] X)
    (hr : ∀ x, (θ.toLinearMap - 1) x ∈ movingLattice θ)
    (hm : LinearMap.det ((movingTwist θ).toLinearMap - 1) ≠ 0) :
    Function.Bijective ((((θ.toLinearMap - 1).baseChange K).ker.mkQ).comp
      ((movingLattice θ).subtype.baseChange K)) ∧
    quotientDet K θ = |(↑(LinearMap.det ((movingTwist θ).toLinearMap - 1) : ℤ) : K)| := by
  let i := (movingLattice θ).subtype
  let p := -((θ.toLinearMap - 1).codRestrict (movingLattice θ) hr)
  let m := (movingTwist θ).toLinearMap - 1
  have hd : 1 - θ.toLinearMap = i.comp p := by
    rw [← neg_sub]
    rfl
  have hp : p.comp i = -m := rfl
  have he : (p.baseChange K).comp (i.baseChange K) = (-m).baseChange K := by
    rw [← LinearMap.baseChange_comp, hp]
  have hdet : |LinearMap.det ((p.baseChange K).comp (i.baseChange K))| = |(↑(LinearMap.det m) : K)| := by
    rw [he, LinearMap.det_baseChange, ← neg_one_smul ℤ m, LinearMap.det_smul]
    simp [abs_mul, abs_pow]
  have hi : Function.Injective ((p.baseChange K).comp (i.baseChange K)) := by
    rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot,
      ← abs_eq_zero, hdet]
    simp [m, hm]
  obtain ⟨hb, hq⟩ := quotient_factorization ((1 - θ.toLinearMap).baseChange K)
    (i.baseChange K) (p.baseChange K) (by rw [hd, LinearMap.baseChange_comp])
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩ (by
      intro x hx
      rw [Submodule.mem_comap, LinearMap.mem_ker, (LinearMap.mem_ker.mp hx), map_zero])
  rw [← neg_sub, LinearMap.baseChange_neg, LinearMap.ker_neg] at hb
  exact ⟨hb, (congrArg abs hq).trans hdet⟩

/-- Compare both quotient determinants with the integral moving determinant. -/
theorem quotientDeterminant : QuotientDeterminantStatement.{u} := by
  intro X _ _ _ θ d hθ
  have hm := moving_det_ne_zero θ hθ
  have hr : ∀ x, d x ∈ movingLattice θ := fun x =>
    (mem_movingLattice_iff θ _).mpr ⟨1, one_ne_zero, by rw [one_smul]; exact ⟨x, rfl⟩⟩
  obtain ⟨hb, hR⟩ := quotient_over ℝ θ hr hm
  have hQ := (quotient_over ℚ θ hr hm).2
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [hQ, hR, Rat.cast_abs, Rat.cast_intCast]
  · rw [hR, movingDet, LinearMap.det_baseChange]
    simp
  · rw [hQ]
    exact abs_pos.mpr (Int.cast_ne_zero.mpr hm)

section Exchange

local notation "σ" => LinearEquiv.prodComm ℤ ℤ ℤ

private theorem exchange_semisimple :
    let d := (σ).toLinearMap - 1
    ∀ x, d (d x) = 0 → d x = 0 := by
  intro d x hx
  have h : x.1 - x.2 - (x.2 - x.1) = 0 := congrArg Prod.fst hx
  change (x.2 - x.1, x.1 - x.2) = (0, 0)
  apply Prod.ext <;> dsimp <;> omega

private theorem exchange_lattice (x : ℤ × ℤ) :
    x ∈ movingLattice σ ↔ x.2 = -x.1 := by
  rw [mem_movingLattice_iff]
  constructor
  · rintro ⟨n, hn, y, hy⟩
    apply mul_left_cancel₀ hn
    have h₁ : y.2 - y.1 = n * x.1 := congrArg Prod.fst hy
    have h₂ : y.1 - y.2 = n * x.2 := congrArg Prod.snd hy
    rw [mul_neg, ← h₁, ← h₂, neg_sub]
  · intro hx
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    refine ⟨(0, x.1), ?_⟩
    change (x.1 - 0, 0 - x.1) = x
    rw [sub_zero, zero_sub, ← hx]

private theorem exchange_det : movingDet σ = 2 := by
  let f := (LinearMap.fst ℤ ℤ ℤ).comp (movingLattice σ).subtype
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      change x.val.1 = y.val.1 at h
      apply Subtype.ext
      exact Prod.ext h (by rw [(exchange_lattice _).mp x.property,
        (exchange_lattice _).mp y.property, h])
    · exact fun z => ⟨⟨(z, -z), (exchange_lattice _).mpr rfl⟩, rfl⟩
  let e := LinearEquiv.ofBijective f hf
  let m := (movingTwist σ).toLinearMap - 1
  have h : e.toLinearMap.comp (m.comp e.symm.toLinearMap) = (-2 : ℤ) • (1 : ℤ →ₗ[ℤ] ℤ) := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change x.val.2 - x.val.1 = -2 * x.val.1
    rw [(exchange_lattice _).mp x.property]
    ring
  rw [movingDet, LinearMap.det_baseChange, ← LinearMap.det_conj m e, h, LinearMap.det_smul,
    Module.finrank_self, map_one]
  norm_num

private theorem exchange_range :
    (kappaRestriction σ).range = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨t, rfl⟩
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply MonoidHom.ext
  intro u
  let x := u.toAdd
  change t.val.toAdditiveRight x.val = (0 : Additive ℂˣ)
  have h : x.val = σ (0, x.val.1) - (0, x.val.1) := by
    change x.val = (x.val.1 - 0, 0 - x.val.1)
    rw [sub_zero, zero_sub, ← (exchange_lattice _).mp x.property]
  rw [h, map_sub, sub_eq_zero]
  have he := t.property (ofAdd (1 : ℤ)) (0, x.val.1)
  rw [twistPowers_one] at he
  exact congrArg Additive.ofMul he

/-- The restriction map has index two under exchange of the two coordinates. -/
theorem exchange : ExchangeStatement := by
  have hr := exchange_range
  have hd := exchange_det
  obtain ⟨_, _, _, ⟨e, _⟩, hcount, _⟩ := kappaFacts σ exchange_semisimple
  have hc : Nat.card (Components (twistPowers σ)) = 1 := by
    rw [Nat.card_congr e.toEquiv, hr, Subgroup.card_bot]
  rw [hc, Nat.cast_one, one_mul, hd] at hcount
  have hi : (kappaRestriction σ).range.index = 2 := by exact_mod_cast hcount
  obtain ⟨_, hQ, hR, _⟩ := quotientDeterminant σ exchange_semisimple
  rw [hd] at hR
  rw [hR] at hQ
  refine ⟨hc, ?_, hi, ?_, hR⟩
  · rwa [hr, Subgroup.index_bot] at hi
  · exact_mod_cast hQ

end Exchange

/-- The determinant comparison and the obstruction to lifting fixed points. -/
theorem determinantFacts : DeterminantStatement.{u} := ⟨quotientDeterminant, exchange⟩

end Langlands.Stabilization.Coefficient
