import Langlands.Endoscopy.Rigid.LevelCartierDual
import Langlands.Endoscopy.Rigid.ClassMap.Characters
import Langlands.GaloisCohomology.Local.Duality.Main

/-! # `H²(Γ, u_{E/F,n})` over a nonarchimedean local field, by local Tate duality -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open CategoryTheory ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
  GaloisCohomology.Local

universe u

section LevelDelta

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The value of `a · N_{E/F}` at the class of the map supported at one point with value `y`. -/
theorem levelCharacter_mk_levelRDelta [IsGalois F K] (i : Level F K) (a : ℕ)
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) (τ : i.Quot) (y : Kˣ)
    (hy : y ^ (i.order : ℕ) = 1) :
    levelCharacter i a ha (QuotientGroup.mk (levelRDelta i τ y hy)) = y ^ a := by
  classical
  change ∏ x : i.Quot, (levelRDelta i τ y hy).val x ^ a = y ^ a
  simp only [levelRDelta_apply, ite_pow, one_pow]
  rw [Finset.prod_ite_eq' Finset.univ τ (fun _ => y ^ a)]
  simp

end LevelDelta

section Pairing

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
  {A : Type u} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A] [Finite A]
  [IsSmoothRep (mulRep (G := K ≃ₐ[F] K) A)]

/-- The Tate pairing of the class of a multiplicative `2`-cocycle `c` with a class `y` of
`H⁰(Γ, Hom(A, Kˣ))` is the invariant of the push-forward of `c` along the character `y`. -/
theorem tatePairing_cohomologyπ_cocycleOfFun {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A}
    (hc : IsTwoCocycle c) (y : cohomology (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) 0) :
    tatePairing F K (mulRep (G := K ≃ₐ[F] K) A) (show 2 + 0 = 2 from rfl)
        (cohomologyπ _ 2 (cocycleOfFun c hc)) y =
      invariant F K (cohomologyπ (mulRep (G := K ≃ₐ[F] K) Kˣ) 2
        (cocycleOfFun (fun σ τ => dualCharacter ((zeroIso _).hom.hom y : _).1 (c σ τ))
          (hc.map _ (dualCharacter_smul ((zeroIso _).hom.hom y).2)))) := by
  rw [tatePairing_apply, cupPairing_cohomologyπ_cocycleOfFun]
  rfl

/-- **Coboundary criterion** over a nonarchimedean local field of characteristic `0`: a
locally constant `2`-cocycle with values in a finite smooth module `A` is a coboundary exactly
when its push-forward along every Galois-equivariant character `A → Kˣ` has invariant `0`
(local Tate duality for `H²(Γ, A) × H⁰(Γ, Hom(A, Kˣ))`). -/
theorem isTwoCoboundary_iff_forall_hasInvariant [CharZero F]
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A} (hc : IsTwoCocycle c) :
    IsTwoCoboundary c ↔ ∀ χ : A →* Kˣ, (∀ (σ : K ≃ₐ[F] K) (a : A), χ (σ • a) = σ • χ a) →
      HasInvariant (invariant F K) (fun σ τ => χ (c σ τ)) 0 := by
  constructor
  · intro hcb χ hχ
    rw [hasInvariant_iff _ (hc.map χ hχ),
      (isTwoCoboundary_iff (fun σ τ => χ (c σ τ)) (hc.map χ hχ)).1 (hcb.map χ hχ)]
    exact map_zero _
  · intro h
    rw [isTwoCoboundary_iff c hc]
    have hM : (Nat.card (mulRep (G := K ≃ₐ[F] K) A) : F) ≠ 0 :=
      Nat.cast_ne_zero.2 Nat.card_pos.ne'
    apply (tatePairing_bijective F K (mulRep (G := K ≃ₐ[F] K) A) hM
      (show 2 + 0 = 2 from rfl)).1
    rw [map_zero]
    ext y
    rw [tatePairing_cohomologyπ_cocycleOfFun, AddMonoidHom.zero_apply]
    have := h _ (dualCharacter_smul ((zeroIso _).hom.hom y).2)
    rwa [hasInvariant_iff] at this

/-- `tatePairing_cohomologyπ_cocycleOfFun` for a class `y` with a prescribed invariant
element. -/
theorem tatePairing_cohomologyπ_cocycleOfFun_of_eq {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → A}
    (hc : IsTwoCocycle c) {φ : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)}
    (hφ : φ ∈ (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)).ρ.invariants)
    (y : cohomology (cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) 0)
    (hy : (((zeroIso _).hom.hom y : _) : cartierDual F K (mulRep (G := K ≃ₐ[F] K) A)) = φ) :
    tatePairing F K (mulRep (G := K ≃ₐ[F] K) A) (show 2 + 0 = 2 from rfl)
        (cohomologyπ _ 2 (cocycleOfFun c hc)) y =
      invariant F K (cohomologyπ (mulRep (G := K ≃ₐ[F] K) Kˣ) 2
        (cocycleOfFun (fun σ τ => dualCharacter φ (c σ τ)) (hc.map _ (dualCharacter_smul hφ)))) := by
  subst hy
  exact tatePairing_cohomologyπ_cocycleOfFun hc y

end Pairing

section Level

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- The coboundary criterion at a finite level: the invariant characters of `u_{E/F,n}` are the
characters `a · N_{E/F}` (`exists_eq_levelCharacter`). -/
theorem isTwoCoboundary_iff_levelCharacter [CharZero F] (i : Level F K)
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i} (hc : IsTwoCocycle c) :
    IsTwoCoboundary c ↔
      ∀ (a : ℕ) (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index),
        HasInvariant (invariant F K) (fun σ τ => levelCharacter i a ha (c σ τ)) 0 := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  rw [isTwoCoboundary_iff_forall_hasInvariant hc]
  constructor
  · intro h a ha
    exact h _ (levelCharacter_smul i a ha)
  · intro h χ hχ
    obtain ⟨a, ha, rfl⟩ := exists_eq_levelCharacter i χ hχ
    exact h a ha

/-- Every `q` with `d q = 0` is the invariant of the push-forward of a `2`-cocycle along the
generator `(n/d) · N_{E/F}`, `d = gcd(n, [E : F])`: the Tate pairing identifies `H²(Γ, u_{E/F,n})`
with the dual of `H⁰(Γ, Hom(u_{E/F,n}, Kˣ))`, in which the generator has order `d`. -/
theorem exists_hasInvariant_levelCharacter [CharZero F] (i : Level F K) (q : RationalModIntegers)
    (hq : Nat.gcd i.order (i.subgroup : Subgroup (K ≃ₐ[F] K)).index • q = 0) :
    ∃ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → LevelU i, IsTwoCocycle c ∧
      ∃ ha : (i.order : ℕ) ∣ (i.order / Nat.gcd i.order
          (i.subgroup : Subgroup (K ≃ₐ[F] K)).index) *
          (i.subgroup : Subgroup (K ≃ₐ[F] K)).index,
        HasInvariant (invariant F K) (fun σ τ => levelCharacter i _ ha (c σ τ)) q := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set n : ℕ := (i.order : ℕ) with hn
  set m : ℕ := (i.subgroup : Subgroup (K ≃ₐ[F] K)).index with hm
  have hn0 : n ≠ 0 := i.order.ne_zero
  have hd : Nat.gcd n m ∣ n := Nat.gcd_dvd_left n m
  have ha : n ∣ n / Nat.gcd n m * m := by
    obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right n m
    refine ⟨m', ?_⟩
    calc n / Nat.gcd n m * m = n / Nat.gcd n m * (Nat.gcd n m * m') := by rw [← hm']
      _ = n / Nat.gcd n m * Nat.gcd n m * m' := by rw [mul_assoc]
      _ = n * m' := by rw [Nat.div_mul_cancel hd]
  have ha0 : n / Nat.gcd n m ≠ 0 := by
    intro h0
    have := Nat.div_mul_cancel hd
    rw [h0, zero_mul] at this
    exact hn0 this.symm
  have hχ₀ : ∀ (σ : K ≃ₐ[F] K) (x : LevelU i),
      levelCharacter i _ ha (σ • x) = σ • levelCharacter i _ ha x :=
    levelCharacter_smul i _ ha
  have hφ₀ := characterDual_mem_invariants (F := F) hχ₀
  obtain ⟨y₀, hzero⟩ : ∃ y₀ : cohomology (cartierDual F K
      (mulRep (G := K ≃ₐ[F] K) (LevelU i))) 0,
      (zeroIso _).hom.hom y₀ = ⟨characterDual (F := F) (levelCharacter i _ ha), hφ₀⟩ :=
    ⟨_, (zeroIso _).inv_hom_id_apply _⟩
  have hinj : Function.Injective (zeroIso (cartierDual F K
      (mulRep (G := K ≃ₐ[F] K) (LevelU i)))).hom.hom :=
    (zeroIso _).toLinearEquiv.injective
  -- `k y₀ = 0` exactly when `((n/d) N_{E/F})^k` is trivial
  have hkey : ∀ k : ℤ, k • y₀ = 0 ↔ ∀ x : LevelU i, levelCharacter i _ ha x ^ k = 1 := by
    intro k
    have e : k • y₀ = 0 ↔ k • (⟨characterDual (F := F) (levelCharacter i _ ha), hφ₀⟩ :
        (cartierDual F K (mulRep (G := K ≃ₐ[F] K) (LevelU i))).ρ.invariants) = 0 := by
      rw [← hzero, ← map_zsmul]
      exact ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩
    rw [e, Subtype.ext_iff]
    change k • characterDual (F := F) (levelCharacter i _ ha) = 0 ↔ _
    constructor
    · intro h x
      have h1 := LinearMap.congr_fun h (Additive.ofMul (α := LevelU i) x)
      change Additive.ofMul (α := Kˣ) (levelCharacter i _ ha x ^ k) = 0 at h1
      exact h1
    · intro h
      apply LinearMap.ext
      intro x
      change Additive.ofMul (α := Kˣ) (levelCharacter i _ ha (Additive.toMul (α := LevelU i) x) ^ k)
        = 0
      rw [h]
      rfl
  have hdy : ((Nat.gcd n m : ℕ) : ℤ) • y₀ = 0 := by
    rw [hkey]
    intro x
    induction x using QuotientGroup.induction_on with
    | H f =>
      change (∏ τ : i.Quot, f.val τ ^ (n / Nat.gcd n m)) ^ ((Nat.gcd n m : ℕ) : ℤ) = 1
      rw [zpow_natCast, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun τ _ => ?_
      rw [← pow_mul, Nat.div_mul_cancel hd]
      exact f.2 τ
  -- a primitive `n`-th root of unity detects the order of the generator
  have : NeZero n := ⟨hn0⟩
  have : NeZero (n : K) := ⟨by exact_mod_cast hn0⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  have hζ : IsPrimitiveRoot (hζ₀.isUnit hn0).unit n := IsPrimitiveRoot.coe_units_iff.mp hζ₀
  have hdvd : ∀ k : ℤ, k • y₀ = 0 → ((Nat.gcd n m : ℕ) : ℤ) ∣ k := by
    intro k hk
    have h1 := (hkey k).1 hk (QuotientGroup.mk (levelRDelta i 1 _ hζ.pow_eq_one))
    rw [levelCharacter_mk_levelRDelta, ← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd] at h1
    have e : (n : ℤ) = ((n / Nat.gcd n m : ℕ) : ℤ) * ((Nat.gcd n m : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hd).symm
    rw [e] at h1
    exact (mul_dvd_mul_iff_left (by exact_mod_cast ha0)).1 h1
  -- the homomorphisms `ℤ/d → H⁰` and `ℤ/d → ℚ/ℤ`, and Baer's criterion
  have hιc : (zmultiplesHom _ y₀) ((Nat.gcd n m : ℕ) : ℤ) = 0 := by
    rw [zmultiplesHom_apply]
    exact hdy
  have hψc : (zmultiplesHom _ q) ((Nat.gcd n m : ℕ) : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact hq
  have hι : Function.Injective (ZMod.lift (Nat.gcd n m) ⟨zmultiplesHom _ y₀, hιc⟩) := by
    rw [injective_iff_map_eq_zero]
    intro a h
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    rw [ZMod.lift_coe] at h
    simp only [zmultiplesHom_apply] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k _).2 (hdvd k h)
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible RationalModIntegers).extension_property_addMonoidHom
    _ hι (ZMod.lift (Nat.gcd n m) ⟨zmultiplesHom _ q, hψc⟩)
  have hψy : ψ y₀ = q := by
    have h1 := DFunLike.congr_fun hψ ((1 : ℤ) : ZMod (Nat.gcd n m))
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, ZMod.lift_coe,
      zmultiplesHom_apply, one_zsmul] at h1
    exact h1
  -- surjectivity of the Tate pairing
  have hM : (Nat.card (mulRep (G := K ≃ₐ[F] K) (LevelU i)) : F) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨x, hx⟩ := (tatePairing_bijective F K (mulRep (G := K ≃ₐ[F] K) (LevelU i)) hM
    (show 2 + 0 = 2 from rfl)).2 ψ
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective _ 2 x
  refine ⟨_, isTwoCocycle_cochainOf z, ha, ?_⟩
  rw [hasInvariant_iff _ ((isTwoCocycle_cochainOf z).map _ hχ₀)]
  have key := tatePairing_cohomologyπ_cocycleOfFun_of_eq (isTwoCocycle_cochainOf z) hφ₀ y₀
    (congrArg Subtype.val hzero)
  rw [cocycleOfFun_cochainOf, hx, hψy] at key
  exact key.symm

end Level

end Langlands.Endoscopy.Rigid
