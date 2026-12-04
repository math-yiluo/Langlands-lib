import Langlands.Global.GeneralLinearResidualRankOneSign
import Mathlib.RepresentationTheory.Irreducible

/-! # The self-intertwiner at equal parameters -/

noncomputable section

open Filter
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

/-- A self-intertwiner of an irreducible representation is determined by
its action on one nonzero linear functional when that action is scalar. -/
theorem eq_smul_id_of_functional [ρ.IsIrreducible] (A : ρ.IntertwiningMap ρ)
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0) (c : ℂ) (h : ∀ v, ℓ (A v) = c * ℓ v) :
    A = c • Representation.IntertwiningMap.id ρ := by
  have hZero : A - c • Representation.IntertwiningMap.id ρ = 0 := by
    rcases Representation.IsIrreducible.surjective_or_eq_zero
        (A - c • Representation.IntertwiningMap.id ρ) with hs | he
    · exfalso
      apply hℓ
      ext v
      obtain ⟨x, rfl⟩ := hs v
      change ℓ (A x - c • x) = 0
      rw [map_sub, map_smul, smul_eq_mul, h, sub_self]
    · exact he
  exact sub_eq_zero.mp hZero

/-- At the equal-parameter point, Whittaker normalization and the normalization
by the shifted pair ratio give the same condition. The two normalization
factors multiply to the ratio of the two reflected values at arguments
near `1`, so this product specializes to one. -/
theorem normalizedIntertwiner_eq_id_at_equal_parameters [ρ.IsIrreducible]
    (N : ρ.IntertwiningMap ρ) (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0)
    {L ε : ℂ → ℂ} (hL₀ : MeromorphicAt L 0) (hFinite : meromorphicOrderAt L 0 ≠ ⊤)
    (hL₁ : ContinuousAt L 1) (hL₁₀ : L 1 ≠ 0)
    (hε : ContinuousAt ε 0) (hε₀ : ε 0 ≠ 0)
    (a b : V → ℂ → ℂ)
    (ha : ∀ v, ContinuousAt (a v) 0 ∧ a v 0 = ℓ (N v))
    (hb : ∀ v, ContinuousAt (b v) 0 ∧ b v 0 = ℓ v)
    (heq : ∀ v, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (ε s * L (1 - s) / L s) * (L s / (L (s + 1) * ε s)) * a v s = b v s) :
    N = Representation.IntertwiningMap.id ρ := by
  have hLeft : ContinuousAt (fun s : ℂ => L (1 - s)) 0 :=
    hL₁.comp_of_eq (by fun_prop) (by simp)
  have hRight : ContinuousAt (fun s : ℂ => L (s + 1)) 0 :=
    hL₁.comp_of_eq (by fun_prop) (by simp)
  have hRight₀ : L ((0 : ℂ) + 1) ≠ 0 := by simpa using hL₁₀
  have hDen : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L (s + 1) ≠ 0 :=
    (hRight.eventually_ne hRight₀).filter_mono nhdsWithin_le_nhds
  have heε : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ε s ≠ 0 :=
    (hε.eventually_ne hε₀).filter_mono nhdsWithin_le_nhds
  have heL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L s ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hL₀).mp hFinite
  have hp (v : V) : ℓ (N v) = 1 * ℓ v := by
    have hCont : ContinuousAt (fun s : ℂ => (L (1 - s) / L (s + 1)) * a v s) 0 :=
      (hLeft.div hRight hRight₀).mul (ha v).1
    have hEq : (fun s : ℂ => (L (1 - s) / L (s + 1)) * a v s) =ᶠ[𝓝[≠] (0 : ℂ)] b v := by
      filter_upwards [heq v, heL, hDen, heε] with s h hs hr hεs
      have hsc : (ε s * L (1 - s) / L s) * (L s / (L (s + 1) * ε s)) =
          L (1 - s) / L (s + 1) := by
        field_simp [hs, hr, hεs]
      rw [hsc] at h
      exact h
    have hValue := ((hCont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (hb v).1).mp hEq).eq_of_nhds
    simpa [hL₁₀, (ha v).2, (hb v).2] using hValue
  simpa only [one_smul] using eq_smul_id_of_functional N ℓ hℓ 1 hp

open CuspidalPairPoles (HasSimplePoleProfile)

/-- Once the normalized equal-parameter operator is the identity, the
completed self-pair scalar supplies the negative identity for the
unnormalized interchange. -/
theorem selfPairIntertwiner_eq_neg_id {Λ ε : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hpole : cond)
    (hε : ∀ s : ℂ, AnalyticAt ℂ ε s ∧ ε s ≠ 0)
    (heq : ∀ᶠ s in codiscrete ℂ, Λ s = ε s * Λ (1 - s))
    (M N : ρ.IntertwiningMap ρ) (hN : N = Representation.IntertwiningMap.id ρ)
    (hM : M = rankOneNormalizingScalar Λ ε 0 • N) :
    M = -Representation.IntertwiningMap.id ρ := by
  rw [hM, (rankOneNormalizingScalar_at_zero hΛ hpole hε heq).2, hN, neg_one_smul]

end Langlands.Global.GeneralLinearResidual
