import Langlands.Galois.CoefficientIdentification
import Langlands.Shimura.Unitary.KottwitzFrameHarrisComparison
import Langlands.Shimura.Unitary.KottwitzFrobeniusOrbits
import Mathlib.FieldTheory.Normal.Closure

/-! # Right-frame roots over the reflex field of the Harris CM datum -/

noncomputable section

open NumberField Function Polynomial

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzDual

universe u v w z uΩ

section Frobenius

variable {K : Type v} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  (θ : ℂ →+* PadicAlgCl p)

/-- The Frobenius permutation on a number field's embeddings is realized by a rational
automorphism of `ℂ`. This uses a comparison of the two algebraically closed fields agreeing
with `θ` on the normal closure, even when `θ` itself is only a field embedding. -/
private theorem exists_complexAut_frobeniusPerm :
    ∃ a : ℂ ≃ₐ[ℚ] ℂ, ∀ i : K →+* ℂ,
      (a : ℂ →+* ℂ).comp i = frobeniusPerm K p θ i := by
  let B := IntermediateField.normalClosure ℚ K ℂ
  let : NumberField B := NumberField.of_module_finite ℚ B
  obtain ⟨e, he⟩ := GaloisRepresentation.exists_padicAlgClComplexEquiv_extending p
    (θ.comp B.val.toRingHom) B.val.toRingHom
  have h (i : K →+* ℂ) (x : K) : e (θ (i x)) = i x :=
    he ((normalClosure.algHomEquiv ℚ K ℂ).symm i.toRatAlgHom x)
  let a := (e.symm.trans ((geometricFrobenius p).toRingEquiv.trans e)).toRatAlgEquiv
  refine ⟨a, fun i => RingHom.ext fun x => ?_⟩
  change e (geometricFrobenius p (e.symm (i x))) = frobeniusPerm K p θ i x
  rw [← h i x, e.symm_apply_apply, ← theta_frobeniusPerm_apply, h]

private theorem exists_complexAut_frobeniusPerm_pow (m : ℕ) :
    ∃ a : ℂ ≃ₐ[ℚ] ℂ, ∀ i : K →+* ℂ,
      (a : ℂ →+* ℂ).comp i = (frobeniusPerm K p θ ^ m) i := by
  obtain ⟨a, ha⟩ := exists_complexAut_frobeniusPerm (K := K) θ
  refine ⟨a ^ m, ?_⟩
  induction m with
  | zero =>
    intro i
    simp only [pow_zero, Equiv.Perm.one_apply]
    rfl
  | succ m ih =>
    intro i
    simp only [pow_succ', Equiv.Perm.mul_apply]
    rw [← ih, ← ha]
    rfl

end Frobenius

section HarrisCM

open Langlands.Global AdelicFunctoriality KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w} {L : Type z}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra K A] [Algebra E A]
  [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  {ι : L →+* K} {τ₀ : L →+* ℂ} {σ : SecondKindInvolution E K A} {n : ℕ}
  (C : HarrisSignatureCharts σ n (harrisCMSection E ι τ₀))
  {p : ℕ} [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)

local notation "ΦH" => harrisCMSection E ι τ₀
local notation "hΦ" => isCMSection_harrisCMSection E ι τ₀

/-- For the Harris CM section, a power of local Frobenius fixes the distinguished
embedding exactly when it preserves the Hodge function. -/
theorem frobeniusPerm_pow_fixes_harrisCM_iff (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (m : ℕ) :
    (frobeniusPerm K p θ ^ m) (ΦH C.distinguished) = ΦH C.distinguished ↔
      ∀ i, C.hodgeFunction ((frobeniusPerm K p θ ^ m) i) = C.hodgeFunction i := by
  obtain ⟨a, ha⟩ := exists_complexAut_frobeniusPerm_pow (K := K) θ m
  simp only [← ha]
  change (a : ℂ →+* ℂ).comp C.distinguishedEmbedding = C.distinguishedEmbedding ↔ _
  rw [← C.mem_fixingSubgroup_distinguishedImage_iff a, ← mem_hodgeStabilizer]
  exact ⟨fun h => C.fixingSubgroup_le_hodgeStabilizer h,
    fun h => C.hodgeStabilizer_le_fixingSubgroup hrank h⟩

/-- At an unramified prime the reflex-field Frobenius period is the inertia degree
of the place of the distinguished embedding, in all the Harris ranks. -/
theorem localDegree_eq_inertiaDegree_harrisCM (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) :
    localDegree p θ C.hodgeFunction = inertiaDegree (harrisPlace p θ (ΦH C.distinguished)) := by
  let f := localDegree p θ C.hodgeFunction
  let a := frobeniusPerm K p θ
  let i₀ := ΦH C.distinguished
  have hf : (a ^ f) i₀ = i₀ := (frobeniusPerm_pow_fixes_harrisCM_iff C θ hrank f).mpr
    (hodgeOrbitDegree_preserves _ _)
  have hfpos : 0 < f := hodgeOrbitDegree_pos _ _
  have hperiodic : IsPeriodicPt a f i₀ := by
    rw [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow]
    exact hf
  have hmin : (a ^ minimalPeriod a i₀) i₀ = i₀ := by
    rw [Equiv.Perm.coe_pow]
    exact iterate_minimalPeriod
  have hle : f ≤ minimalPeriod a i₀ :=
    Nat.find_min' _ ⟨hperiodic.minimalPeriod_pos hfpos,
      (frobeniusPerm_pow_fixes_harrisCM_iff C θ hrank _).mp hmin⟩
  exact (le_antisymm hle (Nat.le_of_dvd hfpos hperiodic.minimalPeriod_dvd)).trans
    (frobeniusOrbitsArePlaces_of_isUnramifiedAt p θ hunr i₀).1

/-- The Hodge dimension for the Harris charts is `n - 1`. -/
theorem hodgeDim_harrisCM : hodgeDim (cmHodge hΦ C.hodgeFunction) = n - 1 := by
  classical
  unfold hodgeDim
  trans cmHodge hΦ C.hodgeFunction (C.distinguished, true) *
    cmHodge hΦ C.hodgeFunction (C.distinguished, false)
  · apply Finset.sum_eq_single C.distinguished
    · intro τ _ hτ
      simp only [cmHodge, cmFactorEmbeddingEquiv_apply, cmFactorEmbedding,
        Bool.false_eq_true, ite_false, harrisCharts_hodgeFunction_conjugate_section hΦ C,
        ite_eq_right hτ, mul_zero]
    · simp
  · simp [cmHodge, cmFactorEmbeddingEquiv_apply, cmFactorEmbedding,
      harrisCharts_hodgeFunction_conjugate_section hΦ C, harrisCharts_hodgeFunction_section hΦ C]

variable [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  (c : UnramifiedChart σ (rationalPrimePlace p) n)

open scoped Classical in
/-- At an unramified prime the right-frame roots use the inverse of each ordinary
position value, with exponent one and the geometric Frobenius normalization of
weight `n - 1`. The rank-two case uses the second real place in the Harris datum. -/
theorem kottwitzFramePolynomialOf_harrisCMCharts
    (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {Ω : Type uΩ} [Field Ω] (s : SqrtPrime (rationalPrimePlace p) Ω) (ξ : c.torus →* Ωˣ)
    (t : Ωˣ × ((E →+* ℝ) → Fin n → Ωˣ)) (ht : IsNormalizedLift c θ (Φ := ΦH) s ξ t) :
    let v := harrisPlace p θ (ΦH C.distinguished)
    let f := inertiaDegree v
    kottwitzFramePolynomialOf θ hΦ C.hodgeFunction
        (harrisCharts_hodgeFunction_add_conjugate hΦ C) s.1 t =
      ∏ j : Fin n, (X - Polynomial.C ((s.1 ^ (f * (n - 1)) *
        (cocharPairing t (normCochar n (frobeniusCMPerm hΦ θ) f
          (harrisBaseWeight (cmHodge hΦ C.hodgeFunction) C.distinguished)) *
          c.positionValue s ξ v j)⁻¹ : Ωˣ) : Ω)) := by
  classical
  dsimp only
  let h := cmHodge hΦ C.hodgeFunction
  let f := localDegree p θ C.hodgeFunction
  let g := frobeniusCMPerm hΦ θ
  let v := harrisPlace p θ (ΦH C.distinguished)
  have hf : (frobeniusPerm K p θ ^ f) (ΦH C.distinguished) = ΦH C.distinguished :=
    (frobeniusPerm_pow_fixes_harrisCM_iff C θ hrank f).mpr (hodgeOrbitDegree_preserves _ _)
  have hfix : ((g ^ f : CMPerm (E →+* ℝ)) : Equiv.Perm _) (C.distinguished, true) =
      (C.distinguished, true) := by
    rw [frobeniusCMPerm_pow_apply_eq_iff]
    exact hf
  have hfalse (τ : E →+* ℝ) : h (τ, false) = if τ = C.distinguished then 1 else 0 := by
    simpa only [h, cmHodge, cmFactorEmbeddingEquiv_apply, cmFactorEmbedding,
      Bool.false_eq_true, ite_false] using
      harrisCharts_hodgeFunction_conjugate_section hΦ C τ
  have h₀ : h (C.distinguished, false) = 1 := by rw [hfalse, ite_eq_left rfl]
  have hτ : ∀ τ, τ ≠ C.distinguished → h (τ, false) = 0 ∨ h (τ, false) = n := by
    intro τ hne
    exact Or.inl (by rw [hfalse, ite_eq_right hne])
  have hdeg : f = inertiaDegree v := localDegree_eq_inertiaDegree_harrisCM C θ hrank hunr
  have hpos : 0 < f := hodgeOrbitDegree_pos _ _
  have hdiv : f / inertiaDegree v = 1 := by rw [← hdeg, Nat.div_self hpos]
  obtain ⟨hper, horb⟩ := frobeniusOrbitsArePlaces_of_isUnramifiedAt p θ hunr (ΦH C.distinguished)
  unfold kottwitzFramePolynomialOf
  rw [kottwitzFrameCharpoly_harris h _ g f _ hτ hfix h₀ s.1 t]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [cocharPairing_normCochar_posCochar_harris hΦ θ c s ξ t ht hf hper horb hpos j]
  rw [hdiv, pow_one, hodgeDim_harrisCM C, hdeg]

end HarrisCM

end Langlands.Shimura.KottwitzDual
