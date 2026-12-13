import Langlands.AbelianVariety.FiniteField.HarrisPrimeCardStatement

/-! # Counting the embeddings inducing a given prime by decomposition groups -/

open NumberField IsDedekindDomain Langlands.Shimura
open scoped Pointwise

namespace Langlands.AbelianVariety

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  (p : ℕ) [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)

section Galois

variable [Algebra F K] [IsGalois F K]

private lemma gal_comp_surjective (φ ψ : K →+* ℂ)
    (he : ψ.comp (algebraMap F K) = φ.comp (algebraMap F K)) :
    ∃ g : Gal(K/F), φ.comp g.toRingEquiv.toRingHom = ψ := by
  let : Algebra F ℂ := (φ.comp (algebraMap F K)).toAlgebra
  let f : Gal(K/F) → (K →ₐ[F] ℂ) := fun g =>
    { φ.comp g.toRingEquiv.toRingHom with
      commutes' := fun x => congrArg φ (g.commutes x) }
  have hf : Function.Bijective f := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, ?_⟩
    · intro g g' h
      ext x
      exact φ.injective (DFunLike.congr_fun h x)
    · rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, AlgHom.card]
  obtain ⟨g, hg⟩ := hf.2 { ψ with commutes' := fun x => DFunLike.congr_fun he x }
  exact ⟨g, congrArg AlgHom.toRingHom hg⟩

omit [IsGalois F K] [NumberField F] in
private lemma prime_comp_iff (φ : K →+* ℂ) (g : Gal(K/F)) :
    harrisPrime p θ (φ.comp g.toRingEquiv.toRingHom) = harrisPrime p θ φ ↔
      g ∈ MulAction.stabilizer Gal(K/F) (harrisPrime p θ φ).asIdeal := by
  rw [MulAction.mem_stabilizer_iff]
  have he (x : 𝓞 K) : x ∈ (harrisPrime p θ (φ.comp g.toRingEquiv.toRingHom)).asIdeal ↔
      g • x ∈ (harrisPrime p θ φ).asIdeal := by rfl
  constructor
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := (MulAction.surjective g : Function.Surjective fun z : 𝓞 K => g • z) x
    rw [Ideal.smul_mem_pointwise_smul_iff, ← he, h]
  · intro h
    apply HeightOneSpectrum.ext
    ext x
    rw [he]
    exact (h ▸ (Ideal.smul_mem_pointwise_smul_iff (a := g)
      (S := (harrisPrime p θ φ).asIdeal) (x := x)) : g • x ∈ (harrisPrime p θ φ).asIdeal ↔ _)

private lemma card_extensions (φ : K →+* ℂ) :
    Nat.card {ψ : K →+* ℂ // ψ.comp (algebraMap F K) = φ.comp (algebraMap F K) ∧
      harrisPrime p θ ψ = harrisPrime p θ φ} =
      Nat.card (MulAction.stabilizer Gal(K/F) (harrisPrime p θ φ).asIdeal) := by
  symm
  apply Nat.card_congr
  let f : MulAction.stabilizer Gal(K/F) (harrisPrime p θ φ).asIdeal →
      {ψ : K →+* ℂ // ψ.comp (algebraMap F K) = φ.comp (algebraMap F K) ∧
        harrisPrime p θ ψ = harrisPrime p θ φ} := fun g =>
    ⟨φ.comp g.val.toRingEquiv.toRingHom, RingHom.ext fun x => congrArg φ (g.val.commutes x),
      (prime_comp_iff p θ φ g.val).mpr g.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro g g' h
    apply Subtype.ext
    ext x
    exact φ.injective (DFunLike.congr_fun (congrArg Subtype.val h) x)
  · rintro ⟨ψ, he, hw⟩
    obtain ⟨g, rfl⟩ := gal_comp_surjective φ ψ he
    exact ⟨⟨g, (prime_comp_iff p θ φ g).mp hw⟩, rfl⟩

end Galois

private lemma card_absolute [IsGalois ℚ K] (φ : K →+* ℂ) :
    Nat.card {ψ : K →+* ℂ // harrisPrime p θ ψ = harrisPrime p θ φ} =
      (harrisPrime p θ φ).asIdeal.ramificationIdx ℤ *
        (harrisPrime p θ φ).asIdeal.inertiaDeg ℤ := by
  have he (ψ : K →+* ℂ) : ψ.comp (algebraMap ℚ K) = φ.comp (algebraMap ℚ K) :=
    Subsingleton.elim _ _
  have h := card_extensions (F := ℚ) p θ φ
  simp only [he, true_and] at h
  let P := (harrisPrime p θ φ).asIdeal
  let q := P.under ℤ
  let : IsGaloisGroup Gal(K/ℚ) ℤ (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  rw [h, Ideal.card_stabilizer_eq q P, Ideal.ramificationIdxIn_eq_ramificationIdx q P Gal(K/ℚ),
    Ideal.inertiaDegIn_eq_inertiaDeg q P Gal(K/ℚ)]

private lemma card_relative [Algebra F K] [IsGalois F K] (w : HeightOneSpectrum (𝓞 K))
    (τ : F →+* ℂ) (hw : w.asIdeal.LiesOver (harrisPrime p θ τ).asIdeal) :
    Nat.card {ψ : K →+* ℂ // ψ.comp (algebraMap F K) = τ ∧ harrisPrime p θ ψ = w} =
      w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) := by
  obtain ⟨φ, rfl, rfl⟩ := (harrisPrime_liesOver_iff p θ τ w).mp hw
  let P := (harrisPrime p θ φ).asIdeal
  let q := (harrisPrime p θ (φ.comp (algebraMap F K))).asIdeal
  let : IsGaloisGroup Gal(K/F) (𝓞 F) (𝓞 K) :=
    IsGaloisGroup.of_isFractionRing Gal(K/F) (𝓞 F) (𝓞 K) F K
  rw [card_extensions, Ideal.card_stabilizer_eq q P,
    Ideal.ramificationIdxIn_eq_ramificationIdx q P Gal(K/F),
    Ideal.inertiaDegIn_eq_inertiaDeg q P Gal(K/F)]

private lemma count_in_tower [Algebra F K] [IsGalois F K] [IsGalois ℚ K]
    (φ : K →+* ℂ) :
    let w := harrisPrime p θ (φ.comp (algebraMap F K))
    Nat.card {τ : F →+* ℂ // harrisPrime p θ τ = w} =
      w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ := by
  classical
  intro w
  let W := harrisPrime p θ φ
  have hw : W.asIdeal.LiesOver w.asIdeal := liesOver_harrisPrime p θ φ
  let A := {τ : F →+* ℂ // harrisPrime p θ τ = w}
  let B (τ : A) := {ψ : K →+* ℂ // ψ.comp (algebraMap F K) = τ.val ∧ harrisPrime p θ ψ = W}
  have he (ψ : K →+* ℂ) (hψ : harrisPrime p θ ψ = W) :
      harrisPrime p θ (ψ.comp (algebraMap F K)) = w := by
    apply HeightOneSpectrum.ext
    have H : W.asIdeal.LiesOver (harrisPrime p θ (ψ.comp (algebraMap F K))).asIdeal :=
      (harrisPrime_liesOver_iff p θ _ _).mpr ⟨ψ, rfl, hψ⟩
    exact H.over.trans hw.over.symm
  let e : (Σ τ : A, B τ) ≃ {ψ : K →+* ℂ // harrisPrime p θ ψ = W} :=
    { toFun := fun x => ⟨x.2.val, x.2.property.2⟩
      invFun := fun ψ => ⟨⟨_, he ψ.val ψ.property⟩, ψ.val, rfl, ψ.property⟩
      left_inv := by rintro ⟨⟨τ, hτ⟩, ψ, h, hψ⟩; change ψ.comp _ = τ at h; subst τ; rfl
      right_inv := fun _ => rfl }
  have hB (τ : A) : Nat.card (B τ) = W.asIdeal.ramificationIdx (𝓞 F) *
      W.asIdeal.inertiaDeg (𝓞 F) :=
    card_relative p θ W τ.val (by rw [τ.property]; exact hw)
  have h := (Nat.card_congr e).trans (card_absolute p θ φ)
  change Nat.card (Sigma B) = W.asIdeal.ramificationIdx ℤ * W.asIdeal.inertiaDeg ℤ at h
  rw [Nat.card_sigma, Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal W.asIdeal,
    Ideal.inertiaDeg_tower (R := ℤ) w.asIdeal W.asIdeal, mul_mul_mul_comm] at h
  simp only [hB, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Ideal.ramificationIdx_pos _ _)
    (Ideal.inertiaDeg_pos _ _)) h

theorem harrisPrimeCard : HarrisPrimeCardStatement := by
  intro F _ _ p _ θ w hw
  obtain ⟨τ, rfl⟩ : w ∈ Set.range (harrisPrime p θ (K := F)) := by
    rw [range_harrisPrime]
    exact hw
  let Ω := AlgebraicClosure F
  have : IsAlgClosure ℚ Ω := ⟨AlgebraicClosure.isAlgClosed F, Algebra.IsAlgebraic.trans ℚ F Ω⟩
  let K := IntermediateField.normalClosure ℚ F Ω
  have : IsGalois ℚ K := IsGalois.mk
  have : NumberField K := ⟨⟩
  have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  let : Algebra F ℂ := τ.toAlgebra
  let φ : K →ₐ[F] ℂ := IsAlgClosed.lift
  have hφ : φ.toRingHom.comp (algebraMap F K) = τ := RingHom.ext fun x => φ.commutes x
  have h := count_in_tower (F := F) p θ φ.toRingHom
  rw [hφ] at h
  exact h

end Langlands.AbelianVariety
