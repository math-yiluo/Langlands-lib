import Langlands.Topology.ComplexCharacterExtension
import Langlands.Topology.LocallyProfiniteProof
import Langlands.AlgebraicGeometry.PointTopology.HenselianArchimedeanProof
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Field.ProperSpace

/-! # Extending the quadratic sign to the units of the splitting field -/

noncomputable section
open scoped Classical
open Filter Topology Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.Cover.SignExtension

universe u

private theorem extend_disconnected {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) (ψ : H →* ℂˣ) (hc : Continuous ψ) (hs : ∀ x, ψ x = 1 ∨ ψ x = -1) :
    ∃ χ : G →ₜ* ℂˣ, ∀ x : H, χ x = ψ x := by
  have he : (ψ.ker : Set H) ∈ 𝓝 (1 : H) := by
    have hn : (1 : ℂˣ) ≠ -1 := fun h => (by norm_num : (1 : ℂ) ≠ -1) (congrArg Units.val h : (1 : ℂ) = -1)
    have ht : {(-1 : ℂˣ)}ᶜ ∈ 𝓝 (ψ 1) := isClosed_singleton.isOpen_compl.mem_nhds
      (show ψ 1 ≠ -1 by rwa [map_one])
    filter_upwards [hc.continuousAt.preimage_mem_nhds ht] with x hx
    exact (hs x).resolve_right hx
  rw [show 𝓝 (1 : H) = comap Subtype.val (𝓝 (1 : G)) from nhds_subtype_eq_comap] at he
  obtain ⟨U, hU, hsub⟩ := mem_comap.mp he
  obtain ⟨V, _, hV⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
  let f := (QuotientGroup.mk' V.toSubgroup).comp H.subtype
  have hk : f.rangeRestrict.ker ≤ ψ.ker := by
    intro x hx
    have hh : f x = 1 := congrArg Subtype.val hx
    exact hsub (hV ((QuotientGroup.eq_one_iff x.val).mp hh))
  let ψ' := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨ψ, hk⟩
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension f.range.subtype
    Subtype.val_injective ψ'
  let θ := χ.comp (QuotientGroup.mk' V.toSubgroup)
  have ht : Continuous θ := by
    apply Langlands.Topology.continuous_monoidHom_of_open_subgroup V.toSubgroup V.isOpen
    have heq : θ.comp V.toSubgroup.subtype = 1 := by
      apply MonoidHom.ext
      intro x
      change χ (x.val : G ⧸ V.toSubgroup) = 1
      rw [(QuotientGroup.eq_one_iff _).mpr x.property, map_one]
    rw [heq]
    exact continuous_const
  refine ⟨⟨θ, ht⟩, fun x => ?_⟩
  exact (DFunLike.congr_fun hχ (f.rangeRestrict x)).trans
    (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _)

section Archimedean

variable {K : Type u} [NontriviallyNormedField K]

private def angular (φ : K →+* ℂ) (hc : Continuous φ) : Kˣ →ₜ* ℂˣ := by
  have hn (x : Kˣ) : φ x ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  let χ : Kˣ →* ℂˣ := {
    toFun x := Units.mk0 (φ x / ‖φ x‖) (div_ne_zero (hn x) (by exact_mod_cast norm_ne_zero_iff.mpr (hn x)))
    map_one' := Units.ext (by change φ (1 : K) / (‖φ 1‖ : ℂ) = 1; simp)
    map_mul' x y := by
      apply Units.ext
      change φ ((x : K) * y) / (‖φ ((x : K) * y)‖ : ℂ) =
        φ x / (‖φ x‖ : ℂ) * (φ y / (‖φ y‖ : ℂ))
      rw [map_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm] }
  refine ⟨χ, Units.isEmbedding_val₀.continuous_iff.mpr ?_⟩
  have hh := hc.comp (Units.continuous_val (M := K))
  exact hh.div (Complex.continuous_ofReal.comp hh.norm) (fun x => by
    exact_mod_cast norm_ne_zero_iff.mpr (hn x))

private theorem real_of_fixed (φ : K →+* ℂ) (j : ℝ →+* K) (hj : ∀ r, φ (j r) = (r : ℂ))
    (σ : K ≃+* K) (hn : σ ≠ 1) (hσ : ∀ r, σ (j r) = j r) (x : K) (hx : σ x = x) :
    (φ x).im = 0 := by
  by_contra hi
  apply hn
  apply RingEquiv.ext
  intro y
  let b := (φ y).im / (φ x).im
  let a := (φ y).re - b * (φ x).re
  have he : y = j a + j b * x := by
    apply φ.injective
    rw [map_add, map_mul, hj, hj]
    apply Complex.ext
    · simp [a]
    · simp [b, hi]
  change σ y = y
  rw [he, map_add, map_mul, hσ, hσ, hx]

private theorem extend_real (φ : K →+* ℂ) (hc : Continuous φ) (j : ℝ →+* K)
    (hj : ∀ r, φ (j r) = (r : ℂ)) (H : Subgroup Kˣ)
    (hmem : ∀ x : Kˣ, ∀ r, (x : K) = j r → x ∈ H)
    (hre : ∀ x : H, (φ x.val).im = 0)
    (ψ : H →* ℂˣ) (hs : ∀ x, ψ x = 1 ∨ ψ x = -1) :
    ∃ χ : Kˣ →ₜ* ℂˣ, ∀ x : H, χ x = ψ x := by
  have hneg : (-1 : Kˣ) ∈ H := hmem _ (-1) (by simp)
  let m : H := ⟨-1, hneg⟩
  obtain ⟨χ, hm, hpos⟩ : ∃ χ : Kˣ →ₜ* ℂˣ, χ m.val = ψ m ∧
      ∀ x : H, 0 ≤ (φ x.val).re → χ x.val = 1 := by
    rcases hs m with he | he
    · exact ⟨1, he.symm, fun _ _ => rfl⟩
    · refine ⟨angular φ hc, ?_, fun x hx => Units.ext ?_⟩
      · rw [he]
        apply Units.ext
        change φ (-1) / (‖φ (-1)‖ : ℂ) = -1
        simp
      · change φ x.val / (‖φ x.val‖ : ℂ) = 1
        have hx0 : φ x.val ≠ 0 := (map_ne_zero _).mpr x.val.ne_zero
        have hr : ((φ x.val).re : ℂ) = φ x.val := by
          apply Complex.ext <;> simp [hre x]
        have hn : ‖φ x.val‖ = (φ x.val).re := by
          conv_lhs => rw [← hr, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
        rw [hn, hr, div_self hx0]
  have hp (x : H) (hx : 0 ≤ (φ x.val).re) : χ x.val = ψ x := by
    let r := Real.sqrt (φ x.val).re
    have hsq : (x.val : K) = j r * j r := by
      apply φ.injective
      rw [map_mul, hj, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hx]
      apply Complex.ext <;> simp [hre x]
    have hn : j r ≠ 0 := fun e => x.val.ne_zero (by rw [hsq, e, zero_mul])
    let y : H := ⟨Units.mk0 (j r) hn, hmem _ r rfl⟩
    have hy : x = y * y := Subtype.ext (Units.ext hsq)
    rw [hpos x hx, hy, map_mul]
    rcases hs y with h | h <;> rw [h] <;> simp
  refine ⟨χ, fun x => ?_⟩
  rcases le_total 0 (φ x.val).re with hx | hx
  · exact hp x hx
  have hx' : 0 ≤ (φ (m * x).val).re := by
    change 0 ≤ (φ ((-1) * (x.val : K))).re
    simpa using hx
  have he := hp (m * x) hx'
  rw [Subgroup.coe_mul, map_mul, map_mul, hm] at he
  exact mul_left_cancel he

end Archimedean

/-- A quadratic sign on fixed units that are fixed by at least one nonidentity
field automorphism extends to all units of the ambient local field. -/
theorem exists_extension {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K]
    (H : Subgroup Kˣ) (hmem : ∀ x : Kˣ, (∀ s : Gal(K/F), s (x : K) = x) → x ∈ H)
    (σ : Gal(K/F)) (hn : σ ≠ 1) (hf : ∀ x : H, σ (x.val : K) = x.val)
    (ψ : H →* ℂˣ) (hc : Continuous ψ) (hs : ∀ x, ψ x = 1 ∨ ψ x = -1) :
    ∃ χ : Kˣ →ₜ* ℂˣ, ∀ x : H, χ x = ψ x := by
  have : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : ProperSpace K := FiniteDimensional.proper F K
  let : NontriviallyNormedField K := {
    non_trivial := by
      obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
      exact ⟨algebraMap F K a, by simpa using ha⟩ }
  by_cases hu : IsUltrametricDist K
  · have : TotallyDisconnectedSpace Kˣ := Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
    exact extend_disconnected H ψ hc hs
  obtain ⟨_, s, hs0, hs1, hrat⟩ := CompleteHenselian.exists_rpow_of_not_ultrametric hu
  obtain ⟨φ, hφ⟩ := CompleteHenselian.exists_complex_rpow hs0 hs1 hrat
  have hcφ := (HenselianArchimedean.uniformContinuous_of_rpow φ hs0 hφ).continuous
  let j := CompleteHenselian.realHom hs0 hrat
  have hj := CompleteHenselian.continuous_realHom hs0 hrat
  have he : ∀ r : ℝ, φ (j r) = (r : ℂ) := by
    have e := Rat.denseRange_cast.equalizer (hcφ.comp hj) Complex.continuous_ofReal
      (funext fun q => by simp [map_ratCast])
    exact fun r => congrFun e r
  have ha (τ : Gal(K/F)) : ∀ r, τ (j r) = j r := by
    have ht : Continuous τ := τ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    have e := Rat.denseRange_cast.equalizer (ht.comp hj) hj (funext fun q => by simp [map_ratCast])
    exact fun r => congrFun e r
  refine extend_real φ hcφ j he H ?_ ?_ ψ hs
  · intro x r hx
    exact hmem x fun τ => by rw [hx, ha]
  · have hne : σ.toRingEquiv ≠ 1 := fun h => hn (AlgEquiv.ext fun x => DFunLike.congr_fun h x)
    exact fun x => real_of_fixed φ j he σ.toRingEquiv hne (ha σ) _ (hf x)

end Langlands.Endoscopy.Cover.SignExtension
