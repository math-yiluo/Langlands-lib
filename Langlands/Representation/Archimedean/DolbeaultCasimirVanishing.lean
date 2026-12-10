import Langlands.Representation.Archimedean.DolbeaultCasimirHomotopy
import Langlands.Representation.Archimedean.DolbeaultCasimirVanishingStatement

/-!
# Vanishing of the Dolbeault cohomology and index off the Casimir scalar

This file proves `DolbeaultCasimirVanishingStatement`. See `DolbeaultCasimirVanishing.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uE uι uC

/-- The alternating sum of the dimensions of an exact sequence
`0 → C₀ → C₁ → ⋯ → C_N → 0` of finite-dimensional spaces vanishes. -/
theorem sum_neg_one_pow_mul_finrank_eq_zero {C : ℕ → Type uC} [∀ q, AddCommGroup (C q)]
    [∀ q, Module ℂ (C q)] (hfin : ∀ q, FiniteDimensional ℂ (C q))
    (d : ∀ q, C q →ₗ[ℂ] C (q + 1))
    (h0 : LinearMap.ker (d 0) = ⊥)
    (hex : ∀ q, LinearMap.ker (d (q + 1)) = LinearMap.range (d q)) (N : ℕ)
    (htop : Subsingleton (C (N + 1))) :
    ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q * (Module.finrank ℂ (C q) : ℤ) = 0 := by
  have hdim : ∀ q, (Module.finrank ℂ (C q) : ℤ) =
      Module.finrank ℂ (LinearMap.ker (d q)) + Module.finrank ℂ (LinearMap.range (d q)) := by
    intro q
    have := hfin q
    have := LinearMap.finrank_range_add_finrank_ker (d q)
    omega
  have hpart : ∀ m, ∑ q ∈ Finset.range (m + 1), (-1 : ℤ) ^ q * (Module.finrank ℂ (C q) : ℤ) =
      (-1) ^ m * Module.finrank ℂ (LinearMap.range (d m)) := by
    intro m
    induction m with
    | zero =>
      rw [Finset.sum_range_one, hdim 0, h0, finrank_bot]
      simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hdim (m + 1), hex m, pow_succ]
      ring
  have hr : Module.finrank ℂ (LinearMap.range (d N)) = 0 := by
    have := hfin (N + 1)
    have h1 : Module.finrank ℂ (C (N + 1)) = 0 := Module.finrank_zero_of_subsingleton
    have h2 := Submodule.finrank_le (LinearMap.range (d N))
    omega
  rw [hpart N, hr]
  simp

namespace HermitianGrading

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (G : HermitianGrading P)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {E : Type uE} [AddCommGroup E] [Module ℂ E]

/-- Postcomposition with an endomorphism of `V` commuting with the actions of `𝔤` and `K`
preserves the cochains. -/
theorem compAlternatingMap_mem_dolbeaultCochains (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σK : Representation ℂ K E)
    (σ : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E) (S : Module.End ℂ V)
    (hSπ : ∀ X v, S (π X v) = π X (S v)) (hSρ : ∀ k v, S (ρ k v) = ρ k (S v)) {q : ℕ}
    {c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)} (hc : c ∈ G.dolbeaultCochains ρ π σK σ q) :
    (LinearMap.llcomp ℂ E V V S).compAlternatingMap c ∈ G.dolbeaultCochains ρ π σK σ q := by
  refine ⟨fun X Y e => ?_, fun k Y e => ?_⟩
  · simp only [LinearMap.compAlternatingMap_apply, LinearMap.llcomp_apply, ← hSπ, hc.1 X Y e,
      map_add, argumentDerivation_apply, map_sum]
  · simp only [LinearMap.compAlternatingMap_apply, LinearMap.llcomp_apply, hc.2 k Y e, hSρ]

/-- `d̄` commutes with postcomposition by an endomorphism of `V` commuting with `𝔤`. -/
theorem dolbeaultDifferential_compAlternatingMap (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (S : Module.End ℂ V) (hSπ : ∀ X v, S (π X v) = π X (S v)) {q : ℕ}
    (c : G.minus [⋀^Fin q]→ₗ[ℂ] (E →ₗ[ℂ] V)) :
    G.dolbeaultDifferential π q ((LinearMap.llcomp ℂ E V V S).compAlternatingMap c) =
      (LinearMap.llcomp ℂ E V V S).compAlternatingMap (G.dolbeaultDifferential π q c) := by
  ext Y e
  simp only [dolbeaultDifferential_apply, LinearMap.compAlternatingMap_apply,
    LinearMap.llcomp_apply, map_sum, map_zsmul, hSπ]

/-- For `𝔭⁻` finite-dimensional, alternating maps of degree `dim 𝔭⁻ + 1` vanish. -/
theorem alternatingMap_eq_zero_of_finrank_lt [FiniteDimensional ℂ G.minus]
    (f : G.minus [⋀^Fin (Module.finrank ℂ G.minus + 1)]→ₗ[ℂ] (E →ₗ[ℂ] V)) : f = 0 := by
  ext Y e
  have hY : ¬LinearIndependent ℂ Y := fun hli => by
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at h
    omega
  simp [f.map_linearDependent Y hY]

end HermitianGrading

open HermitianGrading in
/-- **Vanishing off the Casimir scalar.** -/
theorem dolbeaultCasimirVanishing : DolbeaultCasimirVanishingStatement := by
  intro K _ L _ _ _ P G ι _ a b hsym hinv hK E _ _ σK σ cE hσ V _ _ ρ π hcov hbij
  obtain ⟨hd, hdd, hh, hnat, -, -, hcE⟩ := dolbeaultCasimirHomotopy G hsym hinv hK ρ π hcov σK σ
  -- The naturality component is not used; instantiating it at `V` fixes its universe level.
  have := @hnat V _ _ π LinearMap.id (fun _ _ => rfl)
  clear this hnat
  obtain ⟨hv, h0⟩ := hcE cE hσ
  set T : Module.End ℂ V := casimirOperator a b π - cE • 1 with hTdef
  have hTapply : ∀ v, T v = casimirOperator a b π v - cE • v := fun v => by
    rw [hTdef, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  have hTπ : ∀ X v, T (π X v) = π X (T v) := by
    intro X v
    have h := LinearMap.congr_fun (casimirOperator_commute hinv π X) v
    simp only [Module.End.mul_apply] at h
    rw [hTapply, hTapply, map_sub, map_smul, h]
  have hTρ : ∀ k v, T (ρ k v) = ρ k (T v) := by
    intro k v
    let γ : L →ₗ[ℂ] L →ₗ[ℂ] V := LinearMap.mk₂ ℂ (fun u w => π u (π w (ρ k v)))
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp)
    have hγ : ∀ u w, γ u w = π u (π w (ρ k v)) := fun _ _ => rfl
    have h := sum_bilin_ad_eq P.ad hK γ k
    simp only [hγ] at h
    rw [hTapply, hTapply, map_sub, map_smul, casimirOperator_apply, casimirOperator_apply,
      map_sum]
    simp only [hcov]
    rw [h]
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective T hbij
  let S : Module.End ℂ V := e.symm.toLinearMap
  have hTS : ∀ v, T (S v) = v := fun v => e.apply_symm_apply v
  have hSπ : ∀ X v, S (π X v) = π X (S v) := by
    intro X v
    apply hbij.1
    rw [hTS, hTπ, hTS]
  have hSρ : ∀ k v, S (ρ k v) = ρ k (S v) := by
    intro k v
    apply hbij.1
    rw [hTS, hTρ, hTS]
  -- in degree `0` the cocycles vanish
  have hz0 : ∀ c ∈ G.dolbeaultCochains ρ π σK σ 0, G.dolbeaultDifferential π 0 c = 0 →
      c = 0 := by
    intro c hc hdc
    ext Y e'
    have h := h0 c hc Y e'
    rw [hdc, map_zero] at h
    simp only [zero_apply, LinearMap.zero_apply] at h
    have hT0 : T (c Y e') = 0 := by
      rw [hTapply]
      exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
    have := hbij.1 (hT0.trans (map_zero T).symm)
    simpa using this
  -- in degree `q + 1` the cocycles are coboundaries
  have hex : ∀ q, ∀ z ∈ G.dolbeaultCochains ρ π σK σ (q + 1),
      G.dolbeaultDifferential π (q + 1) z = 0 →
        ∃ c ∈ G.dolbeaultCochains ρ π σK σ q, G.dolbeaultDifferential π q c = z := by
    intro q z hz hdz
    have hz' := G.compAlternatingMap_mem_dolbeaultCochains ρ π σK σ S hSπ hSρ hz
    have hdz' : G.dolbeaultDifferential π (q + 1)
        ((LinearMap.llcomp ℂ E V V S).compAlternatingMap z) = 0 := by
      rw [G.dolbeaultDifferential_compAlternatingMap π S hSπ, hdz, LinearMap.compAlternatingMap_zero]
    refine ⟨(2 : ℂ) • G.dolbeaultHomotopy a b π q
      ((LinearMap.llcomp ℂ E V V S).compAlternatingMap z),
      Submodule.smul_mem _ _ (hh q _ hz'), ?_⟩
    ext Y e'
    have h := hv q _ hz' Y e'
    rw [hdz', map_zero] at h
    simp only [zero_apply, LinearMap.zero_apply, add_zero] at h
    rw [map_smul, smul_apply, LinearMap.smul_apply, h, ← hTapply]
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.llcomp_apply, hTS, smul_smul]
    norm_num
  let d : ∀ q, G.dolbeaultCochains ρ π σK σ q →ₗ[ℂ] G.dolbeaultCochains ρ π σK σ (q + 1) :=
    fun q => (G.dolbeaultDifferential π q).restrict (hd q)
  refine ⟨fun q => ?_, fun hfin => ?_⟩
  · rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    intro z _
    obtain ⟨hzC, hzK⟩ := Submodule.mem_inf.mp z.2
    cases q with
    | zero =>
      show z ∈ (⊥ : Submodule ℂ _)
      rw [Submodule.mem_bot]
      exact Subtype.ext (hz0 z.1 hzC (LinearMap.mem_ker.mp hzK))
    | succ q =>
      obtain ⟨c, hc, hdc⟩ := hex q z.1 hzC (LinearMap.mem_ker.mp hzK)
      exact ⟨c, hc, hdc⟩
  · have hker : LinearMap.ker (d 0) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact Subtype.ext (hz0 c.1 c.2 (congrArg Subtype.val hc))
    have hexact : ∀ q, LinearMap.ker (d (q + 1)) = LinearMap.range (d q) := by
      intro q
      ext c
      constructor
      · intro hc
        obtain ⟨c', hc', h⟩ :=
          hex q c.1 c.2 (congrArg Subtype.val (LinearMap.mem_ker.mp hc))
        exact ⟨⟨c', hc'⟩, Subtype.ext h⟩
      · rintro ⟨c', rfl⟩
        exact LinearMap.mem_ker.mpr (Subtype.ext (hdd q c'.1))
    have htop : Subsingleton (G.dolbeaultCochains ρ π σK σ (Module.finrank ℂ G.minus + 1)) :=
      ⟨fun x y => Subtype.ext ((G.alternatingMap_eq_zero_of_finrank_lt x.1).trans
        (G.alternatingMap_eq_zero_of_finrank_lt y.1).symm)⟩
    rw [dolbeaultIndex]
    exact sum_neg_one_pow_mul_finrank_eq_zero
      (C := fun q => G.dolbeaultCochains ρ π σK σ q) hfin d hker hexact _ htop

end Langlands.Archimedean
