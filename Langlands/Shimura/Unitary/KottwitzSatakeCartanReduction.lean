import Langlands.Shimura.Satake.CartanSatakeDominant
import Langlands.Shimura.Unitary.KottwitzSatakeDominant
import Langlands.Shimura.Unitary.KottwitzSatakeValuation

/-! # Reduction of the normalized Satake isomorphism to a Cartan datum -/

noncomputable section

open scoped Classical

set_option autoImplicit false

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open NumberField KottwitzUnramified KottwitzDual LevelHecke SatakeAlgebra

variable {E : Type u} [Field E] [NumberField E] {n : ℕ}

/-- The dominant cocharacters fixed by a specified CM permutation. -/
def dominantFixedCocharacters (γ : CMPerm (E →+* ℝ)) : Set (Cocharacter E n) :=
  {a | IsDominantCocharacter a ∧ cocharPullback n γ a = a}

private theorem eq_of_dominantFixed {γ : CMPerm (E →+* ℝ)} {p r : ℕ}
    {ψ φ : Cocharacter E n →₀ ℂ} (hψ : ψ ∈ rationalSatakeImage γ p r)
    (hφ : φ ∈ rationalSatakeImage γ p r)
    (he : ∀ a ∈ dominantFixedCocharacters (γ ^ r), ψ a = φ a) : ψ = φ := by
  ext a
  by_cases ha : cocharPullback n (γ ^ r) a = a
  · obtain ⟨s, hs, hd, hf⟩ := exists_weylAct_dominant ha
    rw [← hψ.2.1 s hs a, ← hφ.2.1 s hs a]
    exact he _ ⟨hd, hf⟩
  · have zer (χ : Cocharacter E n →₀ ℂ) (hχ : χ ∈ rationalSatakeImage γ p r) :
        χ a = 0 := Finsupp.notMem_support_iff.mp fun hm => ha (hχ.1 a hm)
    rw [zer ψ hψ, zer φ hφ]

private theorem weight_ne_zero {p : ℕ} [Fact p.Prime] (r : ℕ) (a : Cocharacter E n) :
    (Real.sqrt (p : ℝ) : ℂ) ^ (-(r : ℤ) * twoRhoPairing a) ≠ 0 :=
  zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by
    exact_mod_cast (Fact.out : p.Prime).pos)))

variable {K : Type v} {A : Type w} [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}
variable {J : Subgroup (σ.rationalInvolution.Points S)}
variable (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e J)

set_option maxHeartbeats 600000 in
/-- With the Cartan datum on the dominant fixed cocharacters, a rational image
inclusion gives the full normalized Satake isomorphism. -/
theorem isSatakeIsomorphism_of_cartanDatum (r : ℕ)
    (D : CartanDatum I.iwasawaValuation)
    (hD : D.D = dominantFixedCocharacters (frobeniusCMPerm hΦ θ ^ r))
    (hImage : ∀ f, satakeTransform (σ := σ) (c := c) (θ := θ) (S := S)
      hΦ C e r I f ∈ rationalSatakeImage (frobeniusCMPerm hΦ θ) p r) :
    IsSatakeIsomorphism (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e r I := by
  let T := satakeTransform (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e r I
  have hunit : T 1 = Finsupp.single 0 1 := by
    have h := (satakeRingHom I r).map_one
    rw [satakeRingHom_apply] at h
    exact congrArg AddMonoidAlgebra.coeff h
  have hmul (f g : LevelHeckeAlgebra ℚ J) :
      AddMonoidAlgebra.ofCoeff (T (f * g)) =
        AddMonoidAlgebra.ofCoeff (T f) * AddMonoidAlgebra.ofCoeff (T g) := by
    simpa only [satakeRingHom_apply] using (satakeRingHom I r).map_mul f g
  have hcoeff (f : LevelHeckeAlgebra ℚ J) (a : Cocharacter E n) :
      T f a = ((I.iwasawaValuation.satake ℚ f).coeff a : ℂ) *
        (Real.sqrt (p : ℝ) : ℂ) ^ (-(r : ℤ) * twoRhoPairing a) := by
    rw [I.iwasawaValuation_satake_coeff]
    exact satakeTransform_apply I r f a
  refine ⟨hunit, hmul, ?_, Set.Subset.antisymm (Set.range_subset_iff.mpr hImage) ?_⟩
  · intro f g hfg
    apply D.satake_injective ℚ
    ext a
    have h := DFunLike.congr_fun hfg a
    rw [hcoeff f a, hcoeff g a] at h
    exact_mod_cast mul_right_cancel₀ (weight_ne_zero (p := p) r a) h
  · intro ψ hψ
    obtain ⟨q, hq⟩ := Classical.axiomOfChoice hψ.2.2
    have hs (a : D.D) (ha : q a.val ≠ 0) : a ∈ ψ.support.subtype (· ∈ D.D) := by
      rw [Finset.mem_subtype, Finsupp.mem_support_iff, hq a.val]
      have hq₀ : (q a.val : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr ha
      exact mul_ne_zero hq₀ (weight_ne_zero (p := p) r a.val)
    let b : D.D →₀ ℚ := Finsupp.onFinset _ (fun a : D.D => q a.val) hs
    obtain ⟨f, hf⟩ := D.dominantCoefficients_surjective ℚ b
    refine ⟨f, eq_of_dominantFixed (hImage f) hψ fun a ha => ?_⟩
    let aD : D.D := ⟨a, by rwa [hD]⟩
    have hfa : (I.iwasawaValuation.satake ℚ f).coeff a = q a :=
      congrArg (fun g : D.D →₀ ℚ => g aD) hf
    rw [hcoeff f a, hfa, hq a]

end Langlands.Shimura.KottwitzLocal
