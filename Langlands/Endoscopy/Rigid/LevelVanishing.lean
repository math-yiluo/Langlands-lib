import Langlands.Endoscopy.Rigid.LevelCoboundary

/-! # Finite-level cocycles of `u` that die in a lower level

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Theorem 3.1.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The base field of a local invariant has characteristic zero. -/
theorem charZero_of_isLocalInvariant [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → ClassFieldTheory.Local.RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) : CharZero F := by
  cases hinv with
  | nonarchimedean v t hF h0 => exact h0
  | archimedean hF =>
    rcases hF with hR | hC
    · exact hR.elim fun e =>
        charZero_of_injective_ringHom (f := (e.symm : ℝ →+* F)) e.symm.injective
    · exact hC.elim fun e =>
        charZero_of_injective_ringHom (f := (e.symm : ℂ →+* F)) e.symm.injective

/-- In a separably closed field of characteristic zero every unit has an `n`-th root. -/
theorem exists_pow_eq_of_isSepClosed [IsSepClosed K] [CharZero K] (n : ℕ+) (β : Kˣ) :
    ∃ γ : Kˣ, γ ^ (n : ℕ) = β := by
  have : NeZero ((n : ℕ) : K) := ⟨by exact_mod_cast n.ne_zero⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (β : K) (n : ℕ)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow n.ne_zero] at hz
    exact β.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simp [hz])⟩

variable [IsGalois F K]

/-- The norm hypothesis of `exists_transitionMaps_eq_coboundary` follows from its formulation
for `Γ`-invariant maps: the transition image of an invariant map is the `n`-th power of an
invariant map. -/
theorem exists_prod_fibre_levelInv_eq_pow {l j : Level F K} (h : l ≤ j)
    (hord : j.order = l.order)
    (hD : ∀ f : LevelMaps j, (∀ σ : K ≃ₐ[F] K, σ • f = f) →
      ∃ g : LevelMaps l, (∀ σ : K ≃ₐ[F] K, σ • g = g) ∧ transitionMaps h f = g ^ (l.order : ℕ))
    (e : Kˣ) (he : ∀ ν ∈ (j.subgroup : Subgroup (K ≃ₐ[F] K)), Units.map (ν : K →* K) e = e) :
    ∃ g₀ : Kˣ, (∀ ν ∈ (l.subgroup : Subgroup (K ≃ₐ[F] K)), Units.map (ν : K →* K) g₀ = g₀) ∧
      ∏ x ∈ fibre h 1, levelInv j e x = g₀ ^ (j.order : ℕ) := by
  obtain ⟨g, hg, hfg⟩ := hD (levelInv j e) (smul_levelInv he)
  refine ⟨g 1, fun ν hν => apply_one_fixed_of_smul_eq hg hν, ?_⟩
  have h1 := congrArg (fun f : LevelMaps l => f 1) hfg
  simp only [transitionMaps_apply, hord, Nat.div_self l.order.pos, pow_one] at h1
  rw [h1, hord]
  rfl

/-- **Killing finite-level cocycles.** Let `i` be a level and suppose that there is a level
`j ≥ i` of the same order such that the transition image of every `Γ`-invariant map is the
`n`-th power of an invariant map. Then there is a level `k ≥ i` such that the transition map
`u_k → u_i` sends every locally constant `1`-cocycle to a coboundary. -/
theorem exists_le_transitionU_eq_coboundary
    (hroot : ∀ (n : ℕ+) (β : Kˣ), ∃ γ : Kˣ, γ ^ (n : ℕ) = β) (i : Level F K)
    (hD : ∃ (j : Level F K) (h : i ≤ j), j.order = i.order ∧
      ∀ f : LevelMaps j, (∀ σ : K ≃ₐ[F] K, σ • f = f) →
        ∃ g : LevelMaps i, (∀ σ : K ≃ₐ[F] K, σ • g = g) ∧
          transitionMaps h f = g ^ (i.order : ℕ)) :
    ∃ (k : Level F K) (h : i ≤ k), ∀ z : (K ≃ₐ[F] K) → LevelU k, IsLocallyConstant z →
      (∀ σ τ, z (σ * τ) = z σ * σ • z τ) →
        ∃ x : LevelU i, ∀ σ, transitionU h (z σ) = x⁻¹ * σ • x := by
  obtain ⟨j, hij, hord, hDj⟩ := hD
  refine ⟨j.scale j.card, Level.refinement_trans hij (j.le_scale j.card), fun z hz hcoc => ?_⟩
  obtain ⟨y, hyc, hycoc, hy⟩ := exists_levelR_cocycle_lift j (hroot j.order) z hz hcoc
  obtain ⟨g, hg, hgy⟩ := exists_transitionMaps_eq_coboundary hij hord.symm
    (exists_prod_fibre_levelInv_eq_pow hij hord hDj) (fun σ => (y σ).val)
    (fun σ => (y σ).property) hyc hycoc
  refine ⟨QuotientGroup.mk ⟨g, hg⟩, fun σ => ?_⟩
  rw [← transitionU_comp hij (j.le_scale j.card), ← hy σ, mul_comm]
  change (QuotientGroup.mk (transitionR hij (y σ)) : LevelU i) =
    QuotientGroup.mk (levelRAction i σ ⟨g, hg⟩) * (QuotientGroup.mk ⟨g, hg⟩)⁻¹
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext (hgy σ)

end Langlands.Endoscopy.Rigid
