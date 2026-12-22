import Langlands.Endoscopy.Rigid.Gerbe

/-! # Galois-equivariant characters of the finite levels `u_{E/F,n}`

Every Galois-equivariant character `u_{E/F,n}(K) → Kˣ` is one of the characters `a · N_{E/F}`
(`levelCharacter`); Kaletha, *Rigid inner forms of real and p-adic groups*, proof of
Theorem 3.1.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Delta

variable (i : Level F K)

open Classical in
/-- The element of `R_{E/F}[n](K) = Maps(Γ_{E/F}, μ_n(K))` supported at `τ` with value `y`. -/
def levelRDelta (τ : i.Quot) (y : Kˣ) (hy : y ^ (i.order : ℕ) = 1) : levelR i :=
  ⟨(fun x => if x = τ then y else 1 : i.Quot → Kˣ), fun x => by
    change (if x = τ then y else 1) ^ (i.order : ℕ) = 1
    split_ifs
    · exact hy
    · exact one_pow _⟩

open Classical in
theorem levelRDelta_apply (τ : i.Quot) (y : Kˣ) (hy : y ^ (i.order : ℕ) = 1) (x : i.Quot) :
    (levelRDelta i τ y hy).val x = if x = τ then y else 1 := rfl

theorem levelRDelta_pow (τ : i.Quot) (y : Kˣ) (hy : y ^ (i.order : ℕ) = 1) (k : ℕ)
    (hyk : (y ^ k) ^ (i.order : ℕ) = 1) :
    levelRDelta i τ (y ^ k) hyk = levelRDelta i τ y hy ^ k := by
  classical
  refine Subtype.ext (funext fun x => ?_)
  change (if x = τ then y ^ k else 1) = (if x = τ then y else 1) ^ k
  split_ifs
  · rfl
  · exact (one_pow k).symm

theorem levelRAction_levelRDelta (σ : K ≃ₐ[F] K) (τ : i.Quot) (y : Kˣ)
    (hy : y ^ (i.order : ℕ) = 1) (hy' : (Units.map (σ : K →* K) y) ^ (i.order : ℕ) = 1) :
    levelRAction i σ (levelRDelta i τ y hy) = levelRDelta i (σ • τ) (Units.map (σ : K →* K) y) hy' := by
  classical
  refine Subtype.ext (funext fun x => ?_)
  change Units.map (σ : K →* K) ((levelRDelta i τ y hy).val (σ⁻¹ • x)) =
    (levelRDelta i (σ • τ) (Units.map (σ : K →* K) y) hy').val x
  rw [levelRDelta_apply, levelRDelta_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by rw [← h1, smul_inv_smul]) h2
  · exact absurd (by rw [h2, inv_smul_smul]) h1
  · exact map_one _

variable [IsGalois F K] in
/-- Every element of `R_{E/F}[n](K)` is the product of its values placed at the points of
`Γ_{E/F}`. -/
theorem prod_levelRDelta (f : levelR i) :
    ∏ τ : i.Quot, levelRDelta i τ (f.val τ) (f.property τ) = f := by
  classical
  refine Subtype.ext (funext fun x => ?_)
  rw [Subgroup.val_finsetProd]
  change (∏ τ : i.Quot, ((fun y => if y = τ then f.val τ else 1) : i.Quot → Kˣ)) x = f.val x
  rw [Finset.prod_apply]
  exact (Finset.prod_ite_eq (M := Kˣ) Finset.univ x
    (fun c => (show i.Quot → Kˣ from f.val) c)).trans (by simp only [Finset.mem_univ, ite_true])

end Delta

theorem units_map_inv_apply (σ : K ≃ₐ[F] K) (y : Kˣ) :
    Units.map (σ : K →* K) (Units.map ((σ⁻¹ : K ≃ₐ[F] K) : K →* K) y) = y := by
  ext
  change σ (σ⁻¹ (y : K)) = y
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

variable [IsGalois F K]

/-- **Galois-equivariant characters of `u_{E/F,n}`** (Kaletha, proof of Theorem 3.1): over a
separably closed field of characteristic `0`, every Galois-equivariant character of
`u_{E/F,n}(K)` is `a · N_{E/F}` for some `a` with `n ∣ a [E : F]`. -/
theorem exists_eq_levelCharacter [IsSepClosed K] [CharZero K] (i : Level F K)
    (l : LevelU i →* Kˣ)
    (hl : ∀ (σ : K ≃ₐ[F] K) (x : LevelU i), l (σ • x) = Units.map (σ : K →* K) (l x)) :
    ∃ (a : ℕ) (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
      l = levelCharacter i a ha := by
  set n : ℕ := (i.order : ℕ) with hn
  have hn0 : n ≠ 0 := i.order.ne_zero
  have : NeZero n := ⟨hn0⟩
  have : NeZero (n : K) := ⟨by exact_mod_cast hn0⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  set ζ : Kˣ := (hζ₀.isUnit hn0).unit with hζdef
  have hζ : IsPrimitiveRoot ζ n := IsPrimitiveRoot.coe_units_iff.mp hζ₀
  -- every `n`-th root of unity is a power of `ζ`
  have hpow : ∀ y : Kˣ, y ^ n = 1 → ∃ k : ℕ, ζ ^ k = y := by
    intro y hy
    have hy' : (y : K) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hy, Units.val_one]
    obtain ⟨k, -, hk⟩ := hζ₀.eq_pow_of_pow_eq_one hy'
    exact ⟨k, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hk)⟩
  -- every element of `u_{E/F,n}(K)` is killed by `n`
  have hU : ∀ x : LevelU i, x ^ n = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H f =>
      rw [← QuotientGroup.mk_pow]
      have : f ^ n = 1 := Subtype.ext (funext fun τ => f.property τ)
      rw [this, QuotientGroup.mk_one]
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  obtain ⟨a, ha⟩ := hpow (l (QuotientGroup.mk (levelRDelta i 1 ζ hζn)))
    (by rw [← map_pow, hU, map_one])
  -- the value at the identity coset is the power map `y ↦ y ^ a`
  have h1 : ∀ (y : Kˣ) (hy : y ^ n = 1), l (QuotientGroup.mk (levelRDelta i 1 y hy)) = y ^ a := by
    intro y hy
    obtain ⟨k, rfl⟩ := hpow y hy
    rw [levelRDelta_pow i 1 ζ hζn k hy, QuotientGroup.mk_pow, map_pow, ← ha, ← pow_mul,
      ← pow_mul, mul_comm]
  -- by equivariance, the same power map at every coset
  have hτ : ∀ (τ : i.Quot) (y : Kˣ) (hy : y ^ n = 1),
      l (QuotientGroup.mk (levelRDelta i τ y hy)) = y ^ a := by
    intro τ y hy
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective τ
    set y' : Kˣ := Units.map ((σ⁻¹ : K ≃ₐ[F] K) : K →* K) y with hy'def
    have hy' : y' ^ n = 1 := by rw [hy'def, ← map_pow, hy, map_one]
    have hσ1 : σ • (1 : i.Quot) = (σ : i.Quot) := by
      rw [← QuotientGroup.mk_one, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    have hδ : levelRDelta i (σ : i.Quot) y hy = levelRAction i σ (levelRDelta i 1 y' hy') := by
      rw [levelRAction_levelRDelta i σ 1 y' hy' (by rw [units_map_inv_apply]; exact hy)]
      congr 1
      exact (units_map_inv_apply σ y).symm
    rw [hδ, ← levelUAction_mk]
    change l (σ • (QuotientGroup.mk (levelRDelta i 1 y' hy') : LevelU i)) = _
    rw [hl, h1, map_pow, hy'def, units_map_inv_apply]
  -- hence `l` is `∏_τ f(τ)^a` on `R_{E/F}[n]`
  have key : ∀ f : levelR i, l (QuotientGroup.mk f) = ∏ τ : i.Quot, f.val τ ^ a := by
    intro f
    calc l (QuotientGroup.mk f)
        = (l.comp (QuotientGroup.mk' _))
            (∏ τ : i.Quot, levelRDelta i τ (f.val τ) (f.property τ)) := by
          rw [prod_levelRDelta]; rfl
      _ = ∏ τ : i.Quot, f.val τ ^ a := by
          rw [map_prod]
          exact Finset.prod_congr rfl fun τ _ => hτ τ _ _
  -- the diagonal is killed, so `n ∣ a [E : F]`
  have hdiv : n ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index := by
    let c : levelR i := ⟨(fun _ => ζ : i.Quot → Kˣ), fun _ => hζn⟩
    have hc : (QuotientGroup.mk c : LevelU i) = 1 := by
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact ⟨ζ, hζn, fun _ => rfl⟩
    have h := key c
    rw [hc, map_one] at h
    change 1 = ∏ _τ : i.Quot, ζ ^ a at h
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← Nat.card_eq_fintype_card] at h
    exact (hζ.pow_eq_one_iff_dvd _).mp h.symm
  refine ⟨a, hdiv, QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun f => ?_)⟩
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply, key]
  rfl

end Langlands.Endoscopy.Rigid
