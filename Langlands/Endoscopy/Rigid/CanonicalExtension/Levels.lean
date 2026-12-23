import Langlands.Endoscopy.Rigid.LevelTransition
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof

/-! # The finite levels `u_{E/F,n}`: characters and smoothness of the Galois action -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Character

variable [IsGalois F K] {i j : Level F K}

theorem levelCharacter_mk (i : Level F K) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) (f : levelR i) :
    levelCharacter i a ha (QuotientGroup.mk f) = ∏ x : i.Quot, f.val x ^ a := rfl

theorem levelCharacter_mul (i : Level F K) (a b : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (hab : (i.order : ℕ) ∣ a * b * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) (x : LevelU i) :
    levelCharacter i (a * b) hab x = levelCharacter i a ha x ^ b := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    rw [levelCharacter_mk, levelCharacter_mk, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun y _ => pow_mul _ _ _

/-- The characters `a · N_{E/F}` are Galois equivariant. -/
theorem levelCharacter_smul_eq_map (i : Level F K) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) (σ : K ≃ₐ[F] K)
    (x : LevelU i) :
    levelCharacter i a ha (σ • x) = Units.map (σ : K →* K) (levelCharacter i a ha x) := by
  induction x using QuotientGroup.induction_on with
  | H f =>
    change ∏ y : i.Quot, (σ • f.val) y ^ a = Units.map (σ : K →* K) (∏ y : i.Quot, f.val y ^ a)
    rw [map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm σ⁻¹) _ _ fun y => ?_
    rw [LevelMaps.smul_apply, map_pow]
    rfl

omit [IsGalois F K] in
theorem dvd_transition (h : i ≤ j) {a : ℕ}
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) :
    (j.order : ℕ) ∣ a * ((j.order : ℕ) / i.order) * (j.subgroup : Subgroup (K ≃ₐ[F] K)).index := by
  obtain ⟨s, hs⟩ := h.2
  have hi : 0 < (i.order : ℕ) := i.order.pos
  have h2 : (j.order : ℕ) / i.order = s := by rw [hs, Nat.mul_div_cancel_left _ hi]
  rw [h2, ← Subgroup.relIndex_mul_index h.1, hs]
  have := Nat.mul_dvd_mul ha (dvd_mul_right s
    ((j.subgroup : Subgroup (K ≃ₐ[F] K)).relIndex (i.subgroup : Subgroup (K ≃ₐ[F] K))))
  convert this using 1
  ring

/-- The character `a · N_{E/F}` of `u_{E/F,n}` pulls back along the transition map to the
character `a (m/n) · N_{E'/F}` of `u_{E'/F,m}`. -/
theorem levelCharacter_transitionU_mul (h : i ≤ j) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (hb : (j.order : ℕ) ∣ a * ((j.order : ℕ) / i.order) *
      (j.subgroup : Subgroup (K ≃ₐ[F] K)).index) (x : LevelU j) :
    levelCharacter i a ha (transitionU h x) =
      levelCharacter j (a * ((j.order : ℕ) / i.order)) hb x := by
  classical
  induction x using QuotientGroup.induction_on with
  | H f =>
    change ∏ y : i.Quot, (transitionMaps h f.val y) ^ a =
      ∏ y : j.Quot, f.val y ^ (a * ((j.order : ℕ) / i.order))
    have hmaps : ∀ b ∈ (Finset.univ : Finset j.Quot), quotMap h b ∈ (Finset.univ : Finset i.Quot) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [transitionMaps_apply, ← Finset.prod_pow]
    refine Finset.prod_congr ?_ fun b _ => ?_
    · ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fibre]
    · rw [← pow_mul, mul_comm]

end Character

section Smooth

variable [IsGalois F K]

/-- The stabilizer of a point of `u_{E/F,n}(K)` is open: it contains `Gal(K/E)` intersected with
the stabilizers of the finitely many roots of unity occurring as values. -/
theorem isOpen_stabilizer (i : Level F K) (x : LevelU i) :
    IsOpen (MulAction.stabilizer (K ≃ₐ[F] K) x : Set (K ≃ₐ[F] K)) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hN : ((i.subgroup : Subgroup (K ≃ₐ[F] K)) : Set (K ≃ₐ[F] K)) ∈ nhds 1 :=
    i.subgroup.toOpenSubgroup.isOpen.mem_nhds (one_mem _)
  have hS : ∀ y : i.Quot,
      (MulAction.stabilizer (K ≃ₐ[F] K) ((f.val y : Kˣ) : K) : Set (K ≃ₐ[F] K)) ∈ nhds 1 :=
    fun y => (isOpen_of_forall_apply_eq_mem _ _ fun σ h => h).mem_nhds (one_mem _)
  refine Filter.mem_of_superset (Filter.inter_mem hN (Filter.iInter_mem.2 hS)) ?_
  rintro σ ⟨hσN, hσS⟩
  rw [Set.mem_iInter] at hσS
  change σ • (QuotientGroup.mk f : LevelU i) = QuotientGroup.mk f
  refine congrArg QuotientGroup.mk (Subtype.ext ?_)
  funext y
  change Units.map (σ : K →* K) (f.val (σ⁻¹ • y)) = f.val y
  have hy : σ⁻¹ • y = y := by
    induction y using QuotientGroup.induction_on with
    | H τ =>
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_inv_rev, inv_inv, mul_assoc]
      have := (inferInstance : (i.subgroup : Subgroup (K ≃ₐ[F] K)).Normal).conj_mem σ hσN τ⁻¹
      rwa [inv_inv, mul_assoc] at this
  rw [hy]
  exact Units.ext (hσS y)

/-- The Galois action on `u_{E/F,n}(K)` is smooth. -/
theorem isLocallyConstant_smul (i : Level F K) (x : LevelU i) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • x := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer (K ≃ₐ[F] K) x : Set (K ≃ₐ[F] K)),
    (isOpen_stabilizer i x).preimage (continuous_const.mul continuous_id), ?_, fun τ hτ => ?_⟩
  · show σ⁻¹ * σ ∈ MulAction.stabilizer (K ≃ₐ[F] K) x
    rw [inv_mul_cancel]
    exact one_mem _
  · have hτ' : (σ⁻¹ * τ) • x = x := hτ
    calc τ • x = σ • ((σ⁻¹ * τ) • x) := by rw [smul_smul, mul_inv_cancel_left]
      _ = σ • x := by rw [hτ']

end Smooth

end Langlands.Endoscopy.Rigid
