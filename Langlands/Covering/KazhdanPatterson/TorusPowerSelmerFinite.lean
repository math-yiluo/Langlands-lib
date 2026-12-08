import Langlands.Global.Arithmetic.PowerSelmerFinite
import Langlands.Covering.KazhdanPatterson.KPTorusCenterDecomposition

/-!
# Finiteness of torus power Selmer classes

For a number field `K`, `n ≠ 0`, a finite set `S` of finite places, `c : ℤ` and `r : ℕ`, put
`m = r - 1 + 2rc`. The tuples `t ∈ (Kˣ)ʳ` with `tᵢ / tⱼ` and `tᵢᵐ` in the power Selmer group
of `S` have finite image modulo `torusScalarPowerSubgroup c n r`, the tuples `δ · sⁿ` with `δᵐ` an
`n`-th power.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open NumberField IsDedekindDomain
open Langlands.Global.Arithmetic.IdeleSUnits
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Tuples in `(Kˣ)ʳ` whose coordinate ratios `tᵢ / tⱼ` and powers `tᵢᵐ`, `m = r - 1 + 2rc`, lie
in the power Selmer group of `S` have finite image modulo the tuples `δ · sⁿ` with `δᵐ` an `n`-th
power. -/
theorem finite_image_mk_torusScalarPowerSubgroup {n : ℕ} (hn : n ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (c : ℤ) (r : ℕ) :
    ((QuotientGroup.mk' (torusScalarPowerSubgroup (U := Kˣ) c n r)) ''
      {t : Fin r → Kˣ | (∀ i j, t i / t j ∈ powerSelmer K n S) ∧
        ∀ i, t i ^ ((r : ℤ) - 1 + 2 * r * c) ∈ powerSelmer K n S}).Finite := by
  classical
  set m : ℤ := (r : ℤ) - 1 + 2 * r * c with hm
  let P := (powMonoidHom n : Kˣ →* Kˣ).range
  let X := {t : Fin r → Kˣ | (∀ i j, t i / t j ∈ powerSelmer K n S) ∧
    ∀ i, t i ^ m ∈ powerSelmer K n S}
  let A : Set (Kˣ ⧸ P) := QuotientGroup.mk' P '' (powerSelmer K n S : Set Kˣ)
  have hA : A.Finite := by
    have := finite_map_powerSelmer (K := K) hn S
    have h := Set.toFinite ((powerSelmer K n S).map (QuotientGroup.mk' P) : Set (Kˣ ⧸ P))
    rwa [Subgroup.coe_map] at h
  let Ψ : (Fin r → Kˣ) → (Fin r → Fin r → Kˣ ⧸ P) × (Fin r → Kˣ ⧸ P) :=
    fun t => (fun i j => QuotientGroup.mk' P (t i / t j), fun i => QuotientGroup.mk' P (t i ^ m))
  have hΨ1 (t : Fin r → Kˣ) (i j : Fin r) : (Ψ t).1 i j = QuotientGroup.mk' P (t i / t j) := rfl
  have hΨ2 (t : Fin r → Kˣ) (i : Fin r) : (Ψ t).2 i = QuotientGroup.mk' P (t i ^ m) := rfl
  have hΨ : (Ψ '' X).Finite := by
    refine ((Set.Finite.pi fun _ => Set.Finite.pi fun _ => hA).prod
      (Set.Finite.pi fun _ => hA)).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨fun i _ j _ => ⟨_, ht.1 i j, rfl⟩, fun i _ => ⟨_, ht.2 i, rfl⟩⟩
  have hker {t t' : Fin r → Kˣ} (h : Ψ t = Ψ t') :
      t⁻¹ * t' ∈ torusScalarPowerSubgroup (U := Kˣ) c n r := by
    have h1 (i j : Fin r) : (t⁻¹ * t') i / (t⁻¹ * t') j ∈ P := by
      have h' := congrFun (congrFun (congrArg Prod.fst h) i) j
      rw [hΨ1, hΨ1] at h'
      have h'' := QuotientGroup.eq.mp h'
      rw [inv_div] at h''
      simpa only [Pi.mul_apply, Pi.inv_apply, mul_div_mul_comm, inv_div_inv] using h''
    have h2 (i : Fin r) : (t⁻¹ * t') i ^ m ∈ P := by
      have h' := congrFun (congrArg Prod.snd h) i
      rw [hΨ2, hΨ2] at h'
      have h'' := QuotientGroup.eq.mp h'
      simpa only [Pi.mul_apply, Pi.inv_apply, mul_zpow, inv_zpow] using h''
    show t⁻¹ * t' ∈ scalarPiSubgroup P (P.comap (zpowGroupHom m))
    rw [mem_scalarPiSubgroup]
    rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨i₀⟩⟩
    · exact ⟨1, Subgroup.one_mem _, fun j => isEmptyElim j⟩
    · exact ⟨(t⁻¹ * t') i₀, h2 i₀, fun j => h1 j i₀⟩
  refine (hΨ.image fun y => QuotientGroup.mk' _ (Function.invFunOn Ψ X y)).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  have hex : ∃ a ∈ X, Ψ a = Ψ t := ⟨t, ht, rfl⟩
  obtain ⟨-, heq⟩ := Function.invFunOn_pos hex
  exact ⟨Ψ t, ⟨t, ht, rfl⟩, QuotientGroup.eq.mpr (hker heq)⟩

end Langlands.KazhdanPatterson
