import Langlands.Endoscopy.Rigid.ClassMap.Elements
import Langlands.Endoscopy.Rigid.ClassMap.Section
import Langlands.Cohomology.Profinite.Cyclic.Profinite
import Langlands.Endoscopy.Rigid.ArchimedeanGalois
import Langlands.Endoscopy.Rigid.GerbeCocycles

/-! # Injectivity of `ξ* : Hom(u, Z)^Γ → H²(Γ, Z)` for split `Z`

If `Γ` acts trivially on the characters of the finite module `A`, an algebraic Galois-equivariant
homomorphism `φ : u → A` with `φ(ξ)` a coboundary is trivial (Kaletha, *Rigid inner forms of real
and p-adic groups*, Proposition 3.2): for every character `χ` of `A`, `χ ∘ φ` is a character
`a · N_{E/F}` of a finite level `u_{E/F,n}`, the class `χ(φ(ξ))` has invariant `-a/n` because
`ξ` is the canonical class, and a coboundary has invariant `0`; so `n ∣ a`, `χ ∘ φ = 1`, and the
characters of `A` separate its points.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section LocalInvariant

variable [IsSepClosure F K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

/-- The coboundary `σ(b(τ)) b(στ)⁻¹ b(σ)` of a locally constant `b : Γ → Kˣ` has invariant `0`. -/
theorem hasInvariant_eq_zero_of_coboundary (hinv : IsLocalInvariant F K inv)
    {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {b : (K ≃ₐ[F] K) → Kˣ} (hb : IsLocallyConstant b)
    (hf : ∀ σ τ, f σ τ = Units.map (σ : K →* K) (b τ) * (b (σ * τ))⁻¹ * b σ)
    {q : RationalModIntegers} (h : HasInvariant inv f q) : q = 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  have hπ : cohomologyπ (unitsModule F K) 2 c = 0 := by
    rw [cohomologyπ_two_eq_zero_iff]
    refine ⟨fun σ => Additive.ofMul (b σ), hb.comp _, fun σ τ => ?_⟩
    have hcστ := congrFun hc ![σ, τ]
    change cocycleFunction (unitsModule F K) c ![σ, τ] = _
    rw [hcστ]
    change Additive.ofMul (f σ τ) = Additive.ofMul (Units.map (σ : K →* K) (b τ)) -
      Additive.ofMul (b (σ * τ)) + Additive.ofMul (b σ)
    rw [hf, ofMul_mul, ofMul_mul, ofMul_inv, sub_eq_add_neg]
  rw [hπ, (hinv.eq_zero_iff 0).2 rfl]

end LocalInvariant

/-- `n ∣ a` when `a / n` is an integer. -/
theorem dvd_of_rationalClass_div_eq_zero {a n : ℕ} (hn : 0 < n)
    (h : rationalClass ((a : ℚ) / (n : ℚ)) = 0) : n ∣ a := by
  obtain ⟨k, hk⟩ :=
    (Langlands.ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff _).mp h
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (a : ℚ) = k * n := by rw [hk]; field_simp
  have h2 : (a : ℤ) = k * n := by exact_mod_cast h1
  exact Int.natCast_dvd_natCast.mp ⟨k, by rw [h2, mul_comm]⟩

/-- The character `a · N_{E/F}` of `u_{E/F,n}` is trivial when `n ∣ a`. -/
theorem levelCharacter_eq_one_of_dvd [IsGalois F K] (i : Level F K) {a : ℕ}
    (ha : (i.order : ℕ) ∣ a * (i.subgroup : Subgroup (K ≃ₐ[F] K)).index)
    (hdvd : (i.order : ℕ) ∣ a) : levelCharacter i a ha = 1 := by
  obtain ⟨k, rfl⟩ := hdvd
  refine MonoidHom.ext fun x => ?_
  induction x using QuotientGroup.induction_on with
  | H f =>
    change ∏ y : i.Quot, f.val y ^ ((i.order : ℕ) * k) = 1
    exact Finset.prod_eq_one fun y _ => by rw [pow_mul, f.property y, one_pow]

/-- **Kaletha, Proposition 3.2, injectivity.** Let `W` be a canonical extension with continuous
section `s` and cocycle `ξ`, and let `A` be a finite module on which `Γ` acts trivially through
the characters (`χ(σ a) = σ(χ(a))` for every `χ : A → Kˣ`). An algebraic Galois-equivariant
`φ : u → A` with `φ ∘ ξ` a coboundary is trivial. -/
theorem classMap_injective [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (W : UExtension F K) (hW : W.IsCanonical inv)
    {s : (K ≃ₐ[F] K) → W.carrier} {ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K}
    (hs : Continuous s) (hps : ∀ σ, W.proj (s σ) = σ)
    (hξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹)
    {A : Type*} [CommGroup A] [Finite A] [MulDistribMulAction (K ≃ₐ[F] K) A]
    (hsplit : ∀ (χ : A →* Kˣ) (σ : K ≃ₐ[F] K) (a : A),
      χ (σ • a) = Units.map (σ : K →* K) (χ a))
    {φ : U F K →* A} (hφ : IsAlgebraicHom φ)
    (heq : ∀ (σ : K ≃ₐ[F] K) (x : U F K), φ (σ • x) = σ • φ x)
    (hcob : IsTwoCoboundary fun σ τ => φ (ξ σ τ)) : φ = 1 := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero K := hinv.charZero_sepClosure
  obtain ⟨s₀, ξ₀, hs₀, hps₀, hξ₀, hW₀⟩ := hW
  have hcob₀ : IsTwoCoboundary fun σ τ => φ (ξ₀ σ τ) := by
    have h := (W.isTwoCoboundary_div_comp_iff hs hs₀ hps hps₀ hξ hξ₀ hφ heq
      (fun _ _ => 1)).mp (hcob.inv.congr fun σ τ => (one_mul _).symm)
    exact h.inv.congr fun σ τ => by simp only [one_mul, inv_inv]
  obtain ⟨b, hb, hbξ⟩ := hcob₀
  obtain ⟨i, ψ, rfl⟩ := hφ
  refine MonoidHom.ext fun x => ?_
  by_contra hx
  have hx' : ψ (levelProj i x) ≠ 1 := hx
  have : NeZero ((Monoid.exponent A : ℕ) : K) :=
    ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A K hx'
  obtain ⟨a, ha, hl⟩ := exists_eq_levelCharacter_of_comp i (χ.comp ψ) fun σ y => by
    have h := congrArg χ (heq σ y)
    rw [hsplit] at h
    exact h
  have hq : -rationalClass ((a : ℚ) / ((i.order : ℕ) : ℚ)) = 0 := by
    refine hasInvariant_eq_zero_of_coboundary hinv (b := fun σ => χ (b σ)) (hb.comp χ)
      (fun σ τ => ?_) (hW₀ i a ha)
    rw [← hl]
    have h := congrArg χ (hbξ σ τ)
    rw [map_mul, map_mul, map_inv, hsplit] at h
    exact h
  have hdvd := dvd_of_rationalClass_div_eq_zero i.order.pos (neg_eq_zero.mp hq)
  apply hχ
  have h := congrArg (fun l : LevelU i →* Kˣ => l (levelProj i x)) hl
  simp only [levelCharacter_eq_one_of_dvd i ha hdvd, MonoidHom.one_apply] at h
  exact h

end Langlands.Endoscopy.Rigid
