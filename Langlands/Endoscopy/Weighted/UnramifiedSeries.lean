import Langlands.Endoscopy.Weighted.InvariantMatrix
import Langlands.Galois.FiniteField.Frobenius
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Coefficientwise Frobenius on the generator values of a local parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo InvariantCoordinates LocalField Langlands.Galois.FiniteField

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
    (π : UnramifiedQuotient F Γ) (k K : Type*) [Field k] [Finite k] [Field K] [Finite K]
    [Algebra k K] [Algebra k (SeparableClosure F)]

local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

/-- Coordinates on an unramified disc containing the integers of the extension
cut out by the finite quotient. The chosen lift acts by arithmetic Frobenius. -/
structure UnramifiedSeries where
  embed : PowerSeries K →ₐ[k] Ω
  injective : Function.Injective embed
  integral (f) : 0 ≤ ν (embed f)
  parameter : ν (embed PowerSeries.X) = (↑(1 : ℝ) : WithTop ℝ)
  contains (x : Ω) : 0 ≤ ν x → (∀ τ, π.proj τ = 1 → τ x = x) → ∃ f, embed f = x
  fr : Gal(Ω/F)
  frobenius (f) : fr (embed f) = embed (PowerSeries.map (arithmetic k K).toRingHom f)
  powers (τ : Gal(Ω/F)) : ∃ m : ℕ, π.proj τ = π.proj fr ^ m ∧
    ∀ f, τ (embed f) = (fr ^ m) (embed f)

namespace UnramifiedSeries
variable {π k K} (E : UnramifiedSeries π k K)

theorem valuation_of_coeff_eq {f g : PowerSeries K} {m : ℕ}
    (h : ∀ j : Fin m, PowerSeries.coeff j.val f = PowerSeries.coeff j.val g) :
    ((m : ℝ) : WithTop ℝ) ≤ ν (E.embed f - E.embed g) := by
  have hd : PowerSeries.X ^ m ∣ f - g := PowerSeries.X_pow_dvd_iff.mpr fun j hj => by
    rw [map_sub, h ⟨j, hj⟩, sub_self]
  obtain ⟨z, hz⟩ := hd
  rw [← map_sub, hz, map_mul, map_pow, AddValuation.map_mul, AddValuation.map_pow,
    E.parameter, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  exact le_add_of_nonneg_right (E.integral z)

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {R : RootDatum ι U V}
    [Module.Free ℤ U] [Module.Finite ℤ U] {T : ToralGenerators k R} {δ : Γ →* R.Aut}
    [Algebra k F] [IsScalarTower k F (SeparableClosure F)]

local notation "I" => Fin (Module.finrank ℤ U)

/-- Frobenius alone detects rationality for invariant points defined on the disc. -/
theorem rational_iff_fr (h : LinearAction T δ) (y : I → PowerSeries K) :
    RationalQuotient π δ (point T (fun i => E.embed (y i))) ↔
      ∀ i, E.fr (E.embed (y i)) = ∑ j, matrix T δ (π.proj E.fr) i j • E.embed (y j) := by
  refine ⟨fun ha => (h.rational_iff_matrix π _).mp ha E.fr, fun he => ?_⟩
  let a := point T (fun i => E.embed (y i))
  have hf : a.comp (invariantTransport k R (δ (π.proj E.fr))) =
      (E.fr.restrictScalars k).toAlgHom.comp a := by
    apply point_ext T
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, point_generator]
    have hi := he i
    rw [← h.evaluate, action_apply] at hi
    exact hi.symm
  have hp (m : ℕ) (f : toralInvariants k R) :
      a (invariantTransport k R (δ (π.proj E.fr ^ m)) f) = (E.fr ^ m) (a f) := by
    induction m generalizing f with
    | zero => rw [pow_zero, pow_zero, map_one, map_one]; rfl
    | succ m ih =>
      rw [pow_succ, pow_succ, map_mul, map_mul, AlgEquiv.mul_apply, AlgHom.mul_apply,
        ih, show a (invariantTransport k R (δ (π.proj E.fr)) f) = E.fr (a f) from
          DFunLike.congr_fun hf f]
  intro τ f
  obtain ⟨m, hm, heq⟩ := E.powers τ
  have hval : a = E.embed.comp (MvPolynomial.aeval y |>.comp T.equiv.symm.toAlgHom) := by
    apply point_ext T
    intro i
    simp [a]
  change a (invariantTransport k R (δ (π.proj τ)) f) = τ (a f)
  rw [hm, hp, hval, AlgHom.comp_apply, heq]

/-- Frobenius rationality as an equality in the coefficient field at every order. -/
theorem rational_iff_coeff (h : LinearAction T δ) (y : I → PowerSeries K) :
    RationalQuotient π δ (point T (fun i => E.embed (y i))) ↔
      ∀ (m : ℕ) i, arithmetic k K (PowerSeries.coeff m (y i)) =
        ∑ j, matrix T δ (π.proj E.fr) i j • PowerSeries.coeff m (y j) := by
  rw [E.rational_iff_fr h]
  conv_rhs => rw [forall_comm]
  apply forall_congr'
  intro i
  rw [E.frobenius]
  simp_rw [← map_smul, ← map_sum]
  rw [E.injective.eq_iff, PowerSeries.ext_iff]
  simp only [PowerSeries.coeff_map, map_sum, PowerSeries.coeff_smul]
  rfl

/-- The generators of an integral rational invariant point admit simultaneous
expansions with the prescribed Frobenius law. -/
theorem exists_series (h : LinearAction T δ) {a : toralInvariants k R →ₐ[k] Ω}
    (ha : RationalQuotient π δ a) (hi : ∀ f, 0 ≤ ν (a f)) :
    ∃ y : I → PowerSeries K, (∀ i, E.embed (y i) = a (T.equiv (MvPolynomial.X i))) ∧
      ∀ (m : ℕ) i, arithmetic k K (PowerSeries.coeff m (y i)) =
        ∑ j, matrix T δ (π.proj E.fr) i j • PowerSeries.coeff m (y j) := by
  have hy (i : I) := E.contains (a (T.equiv (MvPolynomial.X i))) (hi _) (by
    intro τ hτ
    rw [← ha, hτ, map_one, map_one]
    rfl)
  choose y he using hy
  refine ⟨y, he, (E.rational_iff_coeff h y).mp ?_⟩
  simp_rw [he]
  rwa [point_values]

end UnramifiedSeries
end Langlands.Endoscopy.Weighted
