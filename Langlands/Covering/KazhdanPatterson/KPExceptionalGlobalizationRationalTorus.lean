import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Global.Arithmetic.LocalGlobalUnitPowers

/-! # Rational diagonal tuples in the power center -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global

universe u

/-- A tuple with trivial product is the product, over `k ≠ j₀`, of the coroot tuples of the roots
`(k, j₀)` at its coordinates. -/
theorem prod_erase_kpCorootTuple {G : Type*} [CommGroup G] {r : ℕ} (j₀ : Fin r) (t : Fin r → G)
    (ht : ∏ k, t k = 1) :
    ∏ k ∈ Finset.univ.erase j₀, kpCorootTuple k j₀ (t k) = t := by
  funext m
  rw [Finset.prod_apply]
  simp only [kpCorootTuple_apply, Pi.mul_apply]
  by_cases hm : m = j₀
  · subst hm
    have hterm : ∀ k ∈ Finset.univ.erase m,
        (Pi.mulSingle k (t k) : Fin r → G) m * (Pi.mulSingle m (t k)⁻¹ : Fin r → G) m =
          (t k)⁻¹ := by
      intro k hk
      rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hk).symm, Pi.mulSingle_eq_same, one_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
    have h2 := Finset.mul_prod_erase Finset.univ t (Finset.mem_univ m)
    rw [ht] at h2
    rw [eq_inv_of_mul_eq_one_right h2, inv_inv]
  · rw [Finset.prod_eq_single_of_mem m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩)]
    · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hm, mul_one]
    · intro k _ hkm
      rw [Pi.mulSingle_eq_of_ne (Ne.symm hkm)]
      by_cases hmj : m = j₀
      · exact absurd hmj hm
      · rw [Pi.mulSingle_eq_of_ne hmj, mul_one]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ}

/-- An element of `Kˣ` whose image in the ideles is an `n`-th power is an `n`-th power in every
finite completion. -/
theorem exists_pow_eq_algebraMap_of_unitEmbedding_mem {x : Kˣ}
    (hx : IdeleGroup.unitEmbedding (𝓞 K) K x ∈ (powMonoidHom n : Ideles K →* Ideles K).range)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ c : v.adicCompletion K, c ^ n = algebraMap K (v.adicCompletion K) x := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨(u : Adeles K).2 v, ?_⟩
  exact congrArg (fun z : Ideles K => (z : Adeles K).2 v) hu

/-- **Kummer descent for ideles.** If `K` contains a primitive `n`-th root of unity, an element of
`Kˣ` whose image in the ideles is an `n`-th power is an `n`-th power in `Kˣ`. -/
theorem mem_range_powMonoidHom_of_unitEmbedding_mem (hn : n ≠ 0)
    (hζ : (primitiveRoots n K).Nonempty) {x : Kˣ}
    (hx : IdeleGroup.unitEmbedding (𝓞 K) K x ∈ (powMonoidHom n : Ideles K →* Ideles K).range) :
    x ∈ (powMonoidHom n : Kˣ →* Kˣ).range := by
  obtain ⟨b, hb⟩ := Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow hn hζ
    (Filter.Eventually.of_forall (exists_pow_eq_algebraMap_of_unitEmbedding_mem hx))
  exact ⟨b, hb⟩

/-- **Rational tuples in the power center.** Let `K` contain a primitive `n`-th root of unity and
let `t` be an `r`-tuple in `Kˣ` with trivial product whose image in the ideles lies in
`torusScalarPowerSubgroup c n r`, the tuples `(δ vⱼⁿ)ⱼ` with `δ ^ (r - 1 + 2rc)` an `n`-th power.
Then `t` is the `n`-th power of a tuple in `Kˣ`. -/
theorem exists_pow_eq_of_unitEmbedding_mem_torusScalarPowerSubgroup (hn : n ≠ 0)
    (hζ : (primitiveRoots n K).Nonempty) (c : ℤ) {r : ℕ} (t : Fin r → Kˣ) (ht : ∏ k, t k = 1)
    (hmem : (fun k => IdeleGroup.unitEmbedding (𝓞 K) K (t k)) ∈
      torusScalarPowerSubgroup (U := Ideles K) c n r) :
    ∃ b : Fin r → Kˣ, b ^ n = t := by
  classical
  let P : Subgroup Kˣ := (powMonoidHom n : Kˣ →* Kˣ).range
  let PI : Subgroup (Ideles K) := (powMonoidHom n : Ideles K →* Ideles K).range
  let ι := IdeleGroup.unitEmbedding (𝓞 K) K
  have hglob (x : Kˣ) (hx : ι x ∈ PI) : x ∈ P :=
    mem_range_powMonoidHom_of_unitEmbedding_mem hn hζ hx
  suffices hP : ∀ j, t j ∈ P by
    choose b hb using hP
    exact ⟨b, funext hb⟩
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · exact fun j => (IsEmpty.false j).elim
  obtain ⟨δ, hδ, hj⟩ := hmem
  change δ ^ ((r : ℤ) - 1 + 2 * r * c) ∈ PI at hδ
  have hj' (j : Fin r) : ι (t j) / δ ∈ PI := hj j
  have hratio (j : Fin r) : t j / t j₀ ∈ P := by
    apply hglob
    rw [map_div, ← div_div_div_cancel_right (ι (t j)) (ι (t j₀)) δ]
    exact PI.div_mem (hj' j) (hj' j₀)
  have he : t j₀ ^ ((r : ℤ) - 1 + 2 * r * c) ∈ P := by
    apply hglob
    rw [map_zpow, ← div_mul_cancel (ι (t j₀)) δ, mul_zpow]
    exact PI.mul_mem (PI.zpow_mem (hj' j₀) _) hδ
  have hr : t j₀ ^ (r : ℤ) ∈ P := by
    have hprod : ∏ j, (t j / t j₀) = (t j₀ ^ (r : ℤ))⁻¹ := by
      rw [Finset.prod_div_distrib, ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_div, zpow_natCast]
    rw [← inv_inv (t j₀ ^ (r : ℤ)), ← hprod]
    exact P.inv_mem (Subgroup.prod_mem P fun j _ => hratio j)
  have h0 : t j₀ ∈ P := by
    have hexp : t j₀ = (t j₀ ^ ((r : ℤ) - 1 + 2 * r * c))⁻¹ * (t j₀ ^ (r : ℤ)) ^ (1 + 2 * c) := by
      rw [← zpow_neg, ← zpow_mul, ← zpow_add]
      conv_lhs => rw [← zpow_one (t j₀)]
      congr 1
      ring
    rw [hexp]
    exact P.mul_mem (P.inv_mem he) (P.zpow_mem hr _)
  intro j
  rw [← div_mul_cancel (t j) (t j₀)]
  exact P.mul_mem (hratio j) h0

end Langlands.KazhdanPatterson
