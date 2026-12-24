import Langlands.Endoscopy.Weighted.DiagonalLaurent
import Langlands.Endoscopy.Weighted.UnramifiedSeries
import Mathlib.FieldTheory.Galois.Infinite

/-! # Extension of unramified series coordinates to local fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.UnramifiedSeries
open Langlands.Galois.FiniteField DiagonalPencil LocalField

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D : Type*} [Field D] [ValuativeRel D] [TopologicalSpace D]
    [IsNonarchimedeanLocalField D] {Γ : Type*} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient D Γ} {k K : Type u} [Field k] [Finite k] [Field K]
    [Finite K] [Algebra k K] [Algebra k (SeparableClosure D)] (U : UnramifiedSeries π k K)

local notation "Ω" => SeparableClosure D

/-- Extend the embedding of the unramified disc to its field of fractions. -/
def laurentEmbed : LaurentSeries K →+* Ω :=
  IsFractionRing.lift (g := U.embed.toRingHom) U.injective

theorem laurentEmbed_apply (x : PowerSeries K) :
    U.laurentEmbed (algebraMap (PowerSeries K) (LaurentSeries K) x) = U.embed x :=
  IsFractionRing.lift_algebraMap _ x

theorem fr_laurentEmbed (x : LaurentSeries K) :
    U.fr (U.laurentEmbed x) =
      U.laurentEmbed (laurentMap (arithmetic k K).toRingHom x) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries K) x
  simp only [map_div₀, U.laurentEmbed_apply, U.frobenius, laurentMap_apply]

theorem powers_laurentEmbed (τ : Gal(Ω/D)) :
    ∃ m : ℕ, π.proj τ = π.proj U.fr ^ m ∧
      ∀ x, τ (U.laurentEmbed x) = (U.fr ^ m) (U.laurentEmbed x) := by
  obtain ⟨m, hm, he⟩ := U.powers τ
  refine ⟨m, hm, fun x => ?_⟩
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries K) x
  simp only [map_div₀, U.laurentEmbed_apply, he]

private theorem fr_scalar (x : PowerSeries k) :
    U.fr (U.embed (PowerSeries.map (algebraMap k K) x)) =
      U.embed (PowerSeries.map (algebraMap k K) x) := by
  rw [U.frobenius]
  apply congrArg U.embed
  ext j
  simp only [PowerSeries.coeff_map]
  exact (arithmetic k K).commutes _

theorem scalar_mem_range (x : LaurentSeries k) :
    U.laurentEmbed (laurentMap (algebraMap k K) x) ∈ (algebraMap D Ω).range := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro τ
  obtain ⟨m, hπ, hm⟩ := U.powers_laurentEmbed τ
  rw [hm]
  have hf : U.fr (U.laurentEmbed (laurentMap (algebraMap k K) x)) =
      U.laurentEmbed (laurentMap (algebraMap k K) x) := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries k) x
    simp only [map_div₀, laurentMap_apply, U.laurentEmbed_apply, U.fr_scalar]
  clear hm hπ
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hf, ih]

/-- Restriction to the Laurent series over the base constants, with values
in the original local field. -/
def baseEmbed : LaurentSeries k →+* D :=
  let e := RingEquiv.ofLeftInverse (Classical.choose_spec (algebraMap D Ω).injective.hasLeftInverse)
  e.symm.toRingHom.comp ((U.laurentEmbed.comp (laurentMap (algebraMap k K))).codRestrict
    (algebraMap D Ω).range U.scalar_mem_range)

theorem map_baseEmbed (x : LaurentSeries k) :
    algebraMap D Ω (U.baseEmbed x) = U.laurentEmbed (laurentMap (algebraMap k K) x) := by
  let e := RingEquiv.ofLeftInverse (Classical.choose_spec (algebraMap D Ω).injective.hasLeftInverse)
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_, U.scalar_mem_range x⟩)

theorem map_baseEmbed_apply (x : PowerSeries k) :
    algebraMap D Ω (U.baseEmbed (algebraMap (PowerSeries k) (LaurentSeries k) x)) =
      U.embed (PowerSeries.map (algebraMap k K) x) := by
  rw [U.map_baseEmbed, laurentMap_apply, U.laurentEmbed_apply]

local notation "ν" => algebraicExtensionAddValuation D Ω

theorem exists_base_series (x : D) (hx : 0 ≤ ν (algebraMap D Ω x)) :
    ∃ f : PowerSeries k, U.baseEmbed (algebraMap (PowerSeries k) (LaurentSeries k) f) = x := by
  obtain ⟨g, hg⟩ := U.contains _ hx (fun τ _ => τ.commutes x)
  have hf : PowerSeries.map (arithmetic k K).toRingHom g = g := by
    apply U.injective
    rw [← U.frobenius, hg, U.fr.commutes]
  have hc (j : ℕ) : PowerSeries.coeff j g ∈ Set.range (algebraMap k K) := by
    apply mem_range_of_arithmetic_fixed
    have hj := congrArg (PowerSeries.coeff j) hf
    rw [PowerSeries.coeff_map] at hj
    exact hj
  choose c he using hc
  have h : PowerSeries.map (algebraMap k K) (PowerSeries.mk c) = g := by
    ext j
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, he]
  refine ⟨PowerSeries.mk c, (algebraMap D Ω).injective ?_⟩
  rw [U.map_baseEmbed_apply, h, hg]

theorem baseEmbed_surjective : Function.Surjective U.baseEmbed := by
  intro x
  by_cases hx : 0 ≤ ν (algebraMap D Ω x)
  · obtain ⟨f, hf⟩ := U.exists_base_series x hx
    exact ⟨_, hf⟩
  have hi : 0 ≤ ν (algebraMap D Ω x⁻¹) := by
    by_contra h
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hn : ν (algebraMap D Ω x) + ν (algebraMap D Ω x⁻¹) < 0 :=
      lt_of_le_of_lt (add_le_of_nonpos_right (lt_of_not_ge h).le) (lt_of_not_ge hx)
    rw [← AddValuation.map_mul, ← map_mul, mul_inv_cancel₀ hx0, map_one,
      AddValuation.map_one] at hn
    exact lt_irrefl _ hn
  obtain ⟨f, hf⟩ := U.exists_base_series x⁻¹ hi
  refine ⟨(algebraMap (PowerSeries k) (LaurentSeries k) f)⁻¹, ?_⟩
  rw [map_inv₀, hf, inv_inv]

/-- The original local field in the series coordinates of the unramified disc. -/
def baseEquiv : LaurentSeries k ≃+* D :=
  RingEquiv.ofBijective U.baseEmbed ⟨U.baseEmbed.injective, U.baseEmbed_surjective⟩

end Langlands.Endoscopy.Weighted.UnramifiedSeries
