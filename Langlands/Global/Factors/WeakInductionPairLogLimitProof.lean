import Langlands.Global.Factors.SpectralPairLogLimitStatement
import Langlands.Global.Factors.WeakInductionPairFactors
import Langlands.Global.Factors.HeckePrimeSumLogLimit
import Langlands.Global.Factors.WeakInductionSpectrumTraces
import Langlands.Automorphic.Unramified.WeakInductionNormTwist
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Global.Factors.HeckeFiniteRamification

/-!
# The twisted self-pair logarithmic series of a weak induction of a Hecke character

This module proves `Langlands.Global.WeakInductionTwistedPairLogLimitStatement`
(`weakInductionTwistedPairLogLimit`). Only the terms with `k = 1` of the logarithmic series
contribute to the limit; the others stay bounded as `σ → 1⁺`. At a place `v` outside a finite
set, the term with `k = 1` is `μ_v(ϖ_v) tr(A_v) tr(A_v⁻¹) q_v^(-σ)`, a sum over the pairs of
places of inertia degree one of `E'` above `v`, hence over the places of inertia degree one
above `v` of the field factors `K_I` of `E' ⊗_E E'`. Each summand is the value at a uniformizer
of the unitary Hecke character `(μ ∘ N) (χ₀ ∘ N_inl) (χ₀ ∘ N_inr)⁻¹` of `K_I`, `χ₀ = χ / |χ|`,
times `q_u^(-σ)`. The series therefore differs by a bounded amount from a sum of prime sums of
unitary Hecke characters, each of which divided by `log (1 / (σ - 1))` tends to `0` or `1`.
See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

open Filter Topology

universe uE uE'

namespace Langlands.Global

open Langlands.Unramified SpectralPairLog
open Langlands.Global.AdelicFunctoriality
open scoped NumberField

namespace WeakInductionPairLog

/-! ### Unitary characters -/

section Unitary

variable {F : Type*} [Field F] [NumberField F]

/-- A Hecke character of finite order is unitary. -/
theorem isUnitary_of_hasFiniteOrder {μ : HeckeCharacter F} (h : μ.HasFiniteOrder) :
    μ.IsUnitary := by
  obtain ⟨N, hN, hμ⟩ := h
  intro a
  have h1 : (μ a) ^ N = 1 := by
    have := congrArg (fun χ : HeckeCharacter F => χ a) hμ
    simpa using this
  have h2 : ‖(μ a : ℂ)‖ ^ N = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, h1]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp h2

/-- The unitary part `χ / |χ|` of a Hecke character. -/
def unitaryPart (χ : HeckeCharacter F) : HeckeCharacter F :=
  CuspidalSatakeBound.normRpow χ (-1) * χ

theorem isUnitary_unitaryPart (χ : HeckeCharacter F) : (unitaryPart χ).IsUnitary := by
  intro x
  have h : 0 < ‖(χ x : ℂ)‖ := norm_pos_iff.2 (χ x).ne_zero
  change ‖((CuspidalSatakeBound.normRpow χ (-1) x * χ x : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul, norm_mul, CuspidalSatakeBound.normRpow_apply, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h.le _), Real.rpow_neg_one,
    inv_mul_cancel₀ h.ne']

/-- The value of the unitary part at a uniformizer. -/
theorem unitaryPart_finiteUniformizerValue (χ : HeckeCharacter F) (w : FinitePlace F) :
    ((unitaryPart χ).finiteUniformizerValue w : ℂ) =
      ((‖(χ.finiteUniformizerValue w : ℂ)‖⁻¹ : ℝ) : ℂ) * (χ.finiteUniformizerValue w : ℂ) := by
  change ((CuspidalSatakeBound.normRpow χ (-1) _ * χ _ : ℂˣ) : ℂ) = _
  rw [Units.val_mul, CuspidalSatakeBound.normRpow_apply, Real.rpow_neg_one]
  rfl

end Unitary

/-! ### Pullbacks along idele class norms -/

section NormPull

variable {F : Type*} {K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]

/-- The pullback of a Hecke character of `F` by the idele class norm of the extension of `F`
defined by a ring homomorphism `ι : F →+* K`. -/
def normPull (χ : HeckeCharacter F) (ι : F →+* K) : HeckeCharacter K :=
  letI := ι.toAlgebra
  χ.comp (ideleClassNorm (K := F) (L := K))

theorem isUnitary_normPull {χ : HeckeCharacter F} (hχ : χ.IsUnitary) (ι : F →+* K) :
    (normPull χ ι).IsUnitary :=
  fun _ => hχ _

/-- The finite places of `K` ramified over `F` along `ι : F →+* K`. -/
def ramifiedPlaces (ι : F →+* K) : Set (FinitePlace K) :=
  letI := ι.toAlgebra
  {q | q.asIdeal.ramificationIdx (𝓞 F) ≠ 1}

theorem finite_ramifiedPlaces (ι : F →+* K) : (ramifiedPlaces ι).Finite := by
  let := ι.toAlgebra
  exact finite_setOf_ramificationIdx_ne_one F K

/-- Let `E ⊆ F` and `ι : F → K` an embedding over `E`. At a place `u` of `K` of inertia degree
one over `E`, unramified over `F` along `ι`, with restriction `w` to `F` along `ι` at which `χ` is
unramified, the pullback of `χ` by the norm takes the value `χ_w(ϖ_w)` at the uniformizer. -/
theorem normPull_finiteUniformizerValue {E : Type*} [Field E] [NumberField E] [Algebra E F]
    [Algebra E K] (ι : F →ₐ[E] K) (χ : HeckeCharacter F) (u : FinitePlace K)
    (hf : u.asIdeal.inertiaDeg (𝓞 E) = 1) (hu : u ∉ ramifiedPlaces (ι : F →+* K))
    (w : FinitePlace F)
    (hw : w.asIdeal = Ideal.comap (NumberField.RingOfIntegers.mapRingHom ι) u.asIdeal)
    (hχ : χ.IsUnramifiedAt w) :
    (normPull χ (ι : F →+* K)).finiteUniformizerValue u = χ.finiteUniformizerValue w := by
  let : Algebra F K := (ι : F →+* K).toAlgebra
  have : IsScalarTower E F K := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have hlies : u.asIdeal.LiesOver w.asIdeal := ⟨hw⟩
  have he : u.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    by_contra h
    exact hu h
  have hfw : u.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    have h := Ideal.inertiaDeg_tower (R := 𝓞 E) w.asIdeal u.asIdeal
    rw [hf] at h
    exact Nat.eq_one_of_mul_eq_one_left h.symm
  have h := Automorphic.Unramified.comp_ideleClassNorm_finiteUniformizerValue χ w ⟨u, hlies⟩ he hχ
  rw [hfw, pow_one] at h
  exact h

end NormPull

/-! ### Prime terms and places above a finite set of places -/

section PrimeTerm

variable {K : Type*} [Field K] [NumberField K]

/-- The term `ψ_u(ϖ_u) q_u^(-σ)` of the prime sum of a Hecke character. -/
def primeTerm (ψ : HeckeCharacter K) (σ : ℝ) (u : FinitePlace K) : ℂ :=
  (ψ.finiteUniformizerValue u : ℂ) * RankinSelberg.spectralPoint (residueCard u) (σ : ℂ)

theorem norm_primeTerm (ψ : HeckeCharacter K) (hψ : ψ.IsUnitary) (σ : ℝ) (u : FinitePlace K) :
    ‖primeTerm ψ σ u‖ = (residueCard u : ℝ) ^ (-σ) := by
  unfold primeTerm
  rw [norm_mul, show ‖(ψ.finiteUniformizerValue u : ℂ)‖ = 1 from hψ _, one_mul,
    HeckePrimeSum.norm_spectralPoint_ofReal]

theorem summable_primeTerm (ψ : HeckeCharacter K) (hψ : ψ.IsUnitary) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun u : FinitePlace K => primeTerm ψ σ u :=
  Summable.of_norm_bounded (HeckePrimeSum.summable_residueCard_rpow hσ)
    fun u => (norm_primeTerm ψ hψ σ u).le

/-- `m (r⁻¹ x) (r⁻¹ y)⁻¹ s = m x y⁻¹ s` for a nonzero real `r`. -/
theorem twist_cancel {r : ℝ} (hr : r ≠ 0) (m x y s : ℂ) :
    m * (((r⁻¹ : ℝ) : ℂ) * x) * (((r⁻¹ : ℝ) : ℂ) * y)⁻¹ * s = m * x * y⁻¹ * s := by
  have hc : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hr
  rw [mul_inv]
  calc m * (((r⁻¹ : ℝ) : ℂ) * x) * ((((r⁻¹ : ℝ) : ℂ))⁻¹ * y⁻¹) * s
      = m * x * y⁻¹ * s * (((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ))⁻¹) := by ring
    _ = m * x * y⁻¹ * s := by rw [mul_inv_cancel₀ hc, mul_one]

end PrimeTerm

section Above

variable {F : Type*} {K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K]

/-- The residue cardinality of a place above `v` is `q_v ^ f`. -/
theorem residueCard_above (v : FinitePlace F) (u : FinitePlacesAbove K v) :
    residueCard u.1 = residueCard v ^ u.1.asIdeal.inertiaDeg (𝓞 F) := by
  have hu := u.2
  have h1 : residueCard u.1 = Ideal.absNorm u.1.asIdeal :=
    CuspidalPairEulerConvergence.residueCardinality_eq_absNorm u.1
  have h2 : residueCard v = Ideal.absNorm v.asIdeal :=
    CuspidalPairEulerConvergence.residueCardinality_eq_absNorm v
  rw [h1, h2, Ideal.absNorm_pow_inertiaDeg v.asIdeal u.1.asIdeal]

open Classical in
/-- The places of `F` below the places of a finite set of places of `K`. -/
def placesUnder (T : Finset (FinitePlace K)) : Finset (FinitePlace F) :=
  T.image fun u => u.under (𝓞 F)

omit [NumberField F] in
theorem notMem_of_notMem_placesUnder {T : Finset (FinitePlace K)} {v : FinitePlace F}
    (hv : v ∉ placesUnder (F := F) T) (u : FinitePlacesAbove K v) : u.1 ∉ T := by
  classical
  intro h
  exact hv (Finset.mem_image.mpr ⟨u.1, h, finitePlacesAbove_under v u⟩)

open Classical in
/-- The places of `K` above the places of a finite set of places of `F`. -/
def placesOver (K : Type*) [Field K] [NumberField K] [Algebra F K] (S : Finset (FinitePlace F)) :
    Finset (FinitePlace K) :=
  S.biUnion fun v => (Finset.univ : Finset (FinitePlacesAbove K v)).image Subtype.val

theorem mem_placesOver {S : Finset (FinitePlace F)} {u : FinitePlace K} :
    u ∈ placesOver K S ↔ u.under (𝓞 F) ∈ S := by
  classical
  unfold placesOver
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hu⟩
    obtain ⟨u', -, rfl⟩ := Finset.mem_image.mp hu
    rw [finitePlacesAbove_under v u']
    exact hv
  · intro h
    exact ⟨_, h, Finset.mem_image.mpr ⟨⟨u, ⟨rfl⟩⟩, Finset.mem_univ _, rfl⟩⟩

/-- The places of `K` outside `placesOver K S` are fibred over the places of `F` outside `S`. -/
def placesOverEquiv (K : Type*) [Field K] [NumberField K] [Algebra F K]
    (S : Finset (FinitePlace F)) :
    (Σ v : {v : FinitePlace F // v ∉ S}, FinitePlacesAbove K v.1) ≃
      {u : FinitePlace K // u ∉ placesOver K S} where
  toFun x := ⟨x.2.1, fun h => x.1.2 (by
    rw [← finitePlacesAbove_under x.1.1 x.2]
    exact mem_placesOver.mp h)⟩
  invFun u := ⟨⟨u.1.under (𝓞 F), fun h => u.2 (mem_placesOver.mpr h)⟩, ⟨u.1, ⟨rfl⟩⟩⟩
  left_inv := by
    rintro ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
    have h : u.under (𝓞 F) = v := finitePlacesAbove_under v ⟨u, hu⟩
    subst h
    rfl
  right_inv _ := rfl

@[simp]
theorem placesOverEquiv_apply_coe (S : Finset (FinitePlace F))
    (x : Σ v : {v : FinitePlace F // v ∉ S}, FinitePlacesAbove K v.1) :
    ((placesOverEquiv K S x : {u : FinitePlace K // u ∉ placesOver K S}) : FinitePlace K) =
      x.2.1 :=
  rfl

/-- The prime sum of a unitary Hecke character of `K` outside the places above `S`, summed
first over the places above each place of `F`. -/
theorem primeSum_placesOver (ψ : HeckeCharacter K) (hψ : ψ.IsUnitary)
    (S : Finset (FinitePlace F)) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun v : {v : FinitePlace F // v ∉ S} =>
        ∑ u : FinitePlacesAbove K v.1, primeTerm ψ σ u.1) ∧
      HeckePrimeSum.primeSum ψ (placesOver K S) σ =
        ∑' v : {v : FinitePlace F // v ∉ S}, ∑ u : FinitePlacesAbove K v.1, primeTerm ψ σ u.1 := by
  have hs : Summable fun u : {u : FinitePlace K // u ∉ placesOver K S} => primeTerm ψ σ u.1 :=
    (summable_primeTerm ψ hψ hσ).subtype _
  have hs' : Summable fun x : (Σ v : {v : FinitePlace F // v ∉ S}, FinitePlacesAbove K v.1) =>
      primeTerm ψ σ x.2.1 := by
    have h := hs.comp_injective (placesOverEquiv K S).injective
    simpa only [Function.comp_def, placesOverEquiv_apply_coe] using h
  refine ⟨?_, ?_⟩
  · have h := hs'.sigma
    simpa only [tsum_fintype] using h
  · have h1 : HeckePrimeSum.primeSum ψ (placesOver K S) σ =
        ∑' u : {u : FinitePlace K // u ∉ placesOver K S}, primeTerm ψ σ u.1 := by
      unfold HeckePrimeSum.primeSum primeTerm
      rfl
    have h2 := (placesOverEquiv K S).tsum_eq fun u => primeTerm ψ σ u.1
    simp only [placesOverEquiv_apply_coe] at h2
    rw [h1, ← h2, hs'.tsum_sigma]
    exact tsum_congr fun v => tsum_fintype _

/-- In the sum of the prime terms over the places above `v`, the places of inertia degree at
least two contribute at most `[K : F] q_v^(-2)`. -/
theorem norm_sum_above_sub_le (ψ : HeckeCharacter K) (hψ : ψ.IsUnitary) (v : FinitePlace F)
    {σ : ℝ} (hσ : 1 < σ) :
    ‖(∑ u : FinitePlacesAbove K v, primeTerm ψ σ u.1) -
        ∑ u ∈ Finset.univ.filter
          (fun u : FinitePlacesAbove K v => u.1.asIdeal.inertiaDeg (𝓞 F) = 1),
          primeTerm ψ σ u.1‖ ≤
      (Module.finrank F K : ℝ) * (residueCard v : ℝ) ^ (-2 : ℝ) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : FinitePlacesAbove K v => u.1.asIdeal.inertiaDeg (𝓞 F) = 1)
    (fun u => primeTerm ψ σ u.1)
  rw [← hsplit, add_sub_cancel_left]
  have hq2 : (2 : ℝ) ≤ residueCard v := HeckePrimeSum.two_le_residueCard v
  have hq1 : (1 : ℝ) ≤ residueCard v := by linarith
  have hq0 : (0 : ℝ) < residueCard v := by linarith
  have hterm : ∀ u ∈ Finset.univ.filter
      (fun u : FinitePlacesAbove K v => ¬ u.1.asIdeal.inertiaDeg (𝓞 F) = 1),
      ‖primeTerm ψ σ u.1‖ ≤ (residueCard v : ℝ) ^ (-2 : ℝ) := by
    intro u hu
    have hf1 : u.1.asIdeal.inertiaDeg (𝓞 F) ≠ 1 := (Finset.mem_filter.mp hu).2
    have hf0 : 0 < u.1.asIdeal.inertiaDeg (𝓞 F) := WeakInductionTraces.inertiaDeg_pos v u
    have hf2 : 2 ≤ u.1.asIdeal.inertiaDeg (𝓞 F) := by omega
    rw [norm_primeTerm ψ hψ, residueCard_above v u, Nat.cast_pow]
    calc ((residueCard v : ℝ) ^ u.1.asIdeal.inertiaDeg (𝓞 F)) ^ (-σ)
        ≤ ((residueCard v : ℝ) ^ 2) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ hq1 hf2) (by linarith)
      _ = (residueCard v : ℝ) ^ (-(2 * σ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
          norm_num
      _ ≤ (residueCard v : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hcard : (Finset.univ.filter
      (fun u : FinitePlacesAbove K v => ¬ u.1.asIdeal.inertiaDeg (𝓞 F) = 1)).card ≤
      Module.finrank F K := by
    calc (Finset.univ.filter
          (fun u : FinitePlacesAbove K v => ¬ u.1.asIdeal.inertiaDeg (𝓞 F) = 1)).card
        ≤ Fintype.card (FinitePlacesAbove K v) := Finset.card_le_univ _
      _ = ∑ _q : FinitePlacesAbove K v, 1 := by simp
      _ ≤ ∑ q : FinitePlacesAbove K v,
            q.1.asIdeal.ramificationIdx (𝓞 F) * q.1.asIdeal.inertiaDeg (𝓞 F) :=
          Finset.sum_le_sum fun q _ => Nat.succ_le_of_lt (Nat.mul_pos
            (Ideal.ramificationIdx_pos (R := 𝓞 F) q.1.asIdeal)
            (WeakInductionTraces.inertiaDeg_pos v q))
      _ = Module.finrank F K := finitePlacesAbove_sum_ramification_inertia v
  calc ‖∑ u ∈ Finset.univ.filter
          (fun u : FinitePlacesAbove K v => ¬ u.1.asIdeal.inertiaDeg (𝓞 F) = 1),
          primeTerm ψ σ u.1‖
      ≤ ∑ u ∈ Finset.univ.filter
          (fun u : FinitePlacesAbove K v => ¬ u.1.asIdeal.inertiaDeg (𝓞 F) = 1),
          ‖primeTerm ψ σ u.1‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ Finset.univ.filter
          (fun u : FinitePlacesAbove K v => ¬ u.1.asIdeal.inertiaDeg (𝓞 F) = 1),
          (residueCard v : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter
          (fun u : FinitePlacesAbove K v => ¬ u.1.asIdeal.inertiaDeg (𝓞 F) = 1)).card : ℝ) *
          (residueCard v : ℝ) ^ (-2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Module.finrank F K : ℝ) * (residueCard v : ℝ) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Above

section Main

variable {E : Type uE} {E' : Type uE'} [Field E] [NumberField E] [Field E'] [NumberField E']
  [Algebra E E']

open DegreeOnePairs

/-- The Hecke character `(μ ∘ N) (χ₀ ∘ N_inl) (χ₀ ∘ N_inr)⁻¹` of the field factor `K_I`, `χ₀` the
unitary part of `χ`. -/
def pairCharacter (χ : HeckeCharacter E') (μ : HeckeCharacter E) (I : FactorIndex E E') :
    HeckeCharacter (Factor E E' I) :=
  μ.comp (ideleClassNorm (K := E) (L := Factor E E' I)) *
    normPull (unitaryPart χ) (inl I : E' →+* Factor E E' I) *
    (normPull (unitaryPart χ) (inr I : E' →+* Factor E E' I))⁻¹

theorem isUnitary_pairCharacter (χ : HeckeCharacter E') {μ : HeckeCharacter E} (hμ : μ.IsUnitary)
    (I : FactorIndex E E') : (pairCharacter χ μ I).IsUnitary := by
  intro a
  have h1 : ‖((μ.comp (ideleClassNorm (K := E) (L := Factor E E' I)) a : ℂˣ) : ℂ)‖ = 1 := hμ _
  have h2 := isUnitary_normPull (isUnitary_unitaryPart χ) (inl I : E' →+* Factor E E' I) a
  have h3 := isUnitary_normPull (isUnitary_unitaryPart χ) (inr I : E' →+* Factor E E' I) a
  change ‖((μ.comp (ideleClassNorm (K := E) (L := Factor E E' I)) a *
    normPull (unitaryPart χ) (inl I : E' →+* Factor E E' I) a *
    (normPull (unitaryPart χ) (inr I : E' →+* Factor E E' I) a)⁻¹ : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul, Units.val_mul, norm_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
    h1, h2, h3]
  simp

theorem pairCharacter_finiteUniformizerValue (χ : HeckeCharacter E') (μ : HeckeCharacter E)
    (I : FactorIndex E E') (v : FinitePlace E) (u : FinitePlacesAbove (Factor E E' I) v)
    (hf : u.1.asIdeal.inertiaDeg (𝓞 E) = 1) (he : u.1.asIdeal.ramificationIdx (𝓞 E) = 1)
    (hμ : μ.IsUnramifiedAt v)
    (hl : u.1 ∉ ramifiedPlaces (inl I : E' →+* Factor E E' I))
    (hr : u.1 ∉ ramifiedPlaces (inr I : E' →+* Factor E E' I))
    (w₁ w₂ : FinitePlace E')
    (hw₁ : w₁.asIdeal = Ideal.comap (NumberField.RingOfIntegers.mapRingHom (inl I)) u.1.asIdeal)
    (hw₂ : w₂.asIdeal = Ideal.comap (NumberField.RingOfIntegers.mapRingHom (inr I)) u.1.asIdeal)
    (hχ₁ : (unitaryPart χ).IsUnramifiedAt w₁) (hχ₂ : (unitaryPart χ).IsUnramifiedAt w₂) :
    ((pairCharacter χ μ I).finiteUniformizerValue u.1 : ℂ) =
      (μ.finiteUniformizerValue v : ℂ) * ((unitaryPart χ).finiteUniformizerValue w₁ : ℂ) *
        ((unitaryPart χ).finiteUniformizerValue w₂ : ℂ)⁻¹ := by
  have h1 := Automorphic.Unramified.comp_ideleClassNorm_finiteUniformizerValue μ v u he hμ
  rw [hf, pow_one] at h1
  have h2 := normPull_finiteUniformizerValue (inl I) (unitaryPart χ) u.1 hf hl w₁ hw₁ hχ₁
  have h3 := normPull_finiteUniformizerValue (inr I) (unitaryPart χ) u.1 hf hr w₂ hw₂ hχ₂
  have h0 : (pairCharacter χ μ I).finiteUniformizerValue u.1 =
      HeckeCharacter.finiteUniformizerValue
          (μ.comp (ideleClassNorm (K := E) (L := Factor E E' I))) u.1 *
        (normPull (unitaryPart χ) (inl I : E' →+* Factor E E' I)).finiteUniformizerValue u.1 *
        ((normPull (unitaryPart χ) (inr I : E' →+* Factor E E' I)).finiteUniformizerValue u.1)⁻¹ :=
    rfl
  rw [h0, h1, h2, h3, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]

/-- Proof of `WeakInductionTwistedPairLogLimitStatement`. -/
theorem weakInductionTwistedPairLogLimit :
    WeakInductionTwistedPairLogLimitStatement.{uE, uE'} := by
  classical
  intro E E' _ _ _ _ _ χ μ hμ n t ht
  have hμu : μ.IsUnitary := isUnitary_of_hasFiniteOrder hμ
  obtain ⟨S₁, hS₁⟩ := WeakInductionTraces.exists_traces ht
  obtain ⟨β, hβ⟩ := WeakInductionTraces.exists_norm_finiteUniformizerValue (E := E) χ
  obtain ⟨Aμ, hAμ⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt E μ
  obtain ⟨Aχ, hAχ⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt E' (unitaryPart χ)
  obtain ⟨d, hd0, hd⟩ := exists_conductor (E := E) (E' := E')
  have hdfin : {v : FinitePlace E | (d : 𝓞 E) ∈ v.asIdeal}.Finite := by
    have hne : Ideal.span {(d : 𝓞 E)} ≠ 0 := by
      rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hd0
    exact (Ideal.finite_factors hne).subset fun v hv => Ideal.dvd_span_singleton.mpr hv
  have hψu : ∀ I, (pairCharacter χ μ I).IsUnitary := isUnitary_pairCharacter χ hμu
  choose T₀ c hc using fun I =>
    HeckePrimeSum.exists_tendsto_primeSum (pairCharacter χ μ I) (hψu I)
  set S₀ : Finset (FinitePlace E) := S₁ ∪ Aμ ∪ placesUnder Aχ ∪ hdfin.toFinset ∪
    Finset.univ.biUnion (fun I : FactorIndex E E' => placesUnder
      (T₀ I ∪ (finite_setOf_ramificationIdx_ne_one E (Factor E E' I)).toFinset ∪
        (finite_ramifiedPlaces (inl I : E' →+* Factor E E' I)).toFinset ∪
        (finite_ramifiedPlaces (inr I : E' →+* Factor E E' I)).toFinset)) with hS₀
  refine ⟨S₀, fun S htS hS => ?_⟩
  have hgood : ∀ v : FinitePlace E, v ∉ S → v ∉ S₁ ∧ μ.IsUnramifiedAt v ∧
      (∀ w : FinitePlacesAbove E' v, (unitaryPart χ).IsUnramifiedAt w.1) ∧
      (d : 𝓞 E) ∉ v.asIdeal ∧
      ∀ (I : FactorIndex E E') (u : FinitePlacesAbove (Factor E E' I) v),
        u.1 ∉ T₀ I ∧ u.1.asIdeal.ramificationIdx (𝓞 E) = 1 ∧
        u.1 ∉ ramifiedPlaces (inl I : E' →+* Factor E E' I) ∧
        u.1 ∉ ramifiedPlaces (inr I : E' →+* Factor E E' I) := by
    intro v hv
    have hv₀ : v ∉ S₀ := fun h => hv (hS h)
    rw [hS₀] at hv₀
    simp only [Finset.mem_union, not_or] at hv₀
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hv₀
    refine ⟨h1, hAμ v h2, fun w => hAχ w.1 (notMem_of_notMem_placesUnder h3 w), ?_, fun I u => ?_⟩
    · intro h
      exact h4 ((Set.Finite.mem_toFinset _).mpr h)
    · have h7 := notMem_of_notMem_placesUnder
        (fun h => h5 (Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ I, h⟩)) u
      simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ne_eq,
        not_not] at h7
      obtain ⟨⟨⟨h8, h9⟩, h10⟩, h11⟩ := h7
      exact ⟨h8, h9, h10, h11⟩
  have hT : ∀ I, T₀ I ⊆ placesOver (Factor E E' I) S := by
    intro I u hu
    rw [mem_placesOver]
    by_contra hnot
    exact ((hgood _ hnot).2.2.2.2 I ⟨u, ⟨rfl⟩⟩).1 hu
  -- bound of the terms
  have hbound : ∀ (σ : ℝ) (x : {v : FinitePlace E // v ∉ S} × ℕ),
      ‖term t t (heckeTwist μ) htS htS x σ‖ ≤
        (n : ℝ) ^ 2 * ((residueCard x.1.1 : ℝ) ^ (-σ)) ^ (x.2 + 1) := by
    intro σ x
    have htr := (hS₁ x.1.1 (hgood x.1.1 x.1.2).1 (fun h => x.1.2 (htS h))).2.2 (x.2 + 1)
    unfold term
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      HeckePrimeSum.norm_spectralPoint_ofReal,
      show ‖heckeTwist μ x.1.1‖ = 1 from hμu _, one_pow, one_mul]
    have h1 : (1 : ℝ) ≤ ‖((x.2 : ℂ) + 1)‖ := by
      rw [show ((x.2 : ℂ) + 1) = ((x.2 + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos _
    exact (div_le_self (by positivity) h1).trans (mul_le_mul_of_nonneg_right htr (by positivity))
  -- the terms with k = 1 as sums over the degree-one places of the factors
  have hkey : ∀ (σ : ℝ) (v : {v : FinitePlace E // v ∉ S}),
      term t t (heckeTwist μ) htS htS (v, 0) σ =
        ∑ I : FactorIndex E E', ∑ u ∈ Finset.univ.filter
          (fun u : FinitePlacesAbove (Factor E E' I) v.1 => u.1.asIdeal.inertiaDeg (𝓞 E) = 1),
          primeTerm (pairCharacter χ μ I) σ u.1 := by
    intro σ v
    obtain ⟨hv1, hvμ, hvχ, hvd, hvI⟩ := hgood v.1 v.2
    obtain ⟨htr, hdual, -⟩ := hS₁ v.1 hv1 (fun h => v.2 (htS h))
    have hterm0 : term t t (heckeTwist μ) htS htS (v, 0) σ =
        heckeTwist μ v.1 * t.powerTrace v.1 (fun h => v.2 (htS h)) 1 *
          dualPowerTrace t v.1 (fun h => v.2 (htS h)) 1 *
          RankinSelberg.spectralPoint (residueCard v.1) σ := by
      simp only [term, zero_add, pow_one, Nat.cast_zero, div_one]
    rw [hterm0, htr, hdual]
    have hpt : ∀ x : (Σ I : FactorIndex E E',
          {u : FinitePlacesAbove (Factor E E' I) v.1 // u.1.asIdeal.inertiaDeg (𝓞 E) = 1}),
        primeTerm (pairCharacter χ μ x.1) σ x.2.1.1 =
          heckeTwist μ v.1 *
            (χ.finiteUniformizerValue (placePairEquiv v.1 hd hvd x).1.1.1 : ℂ) *
            (χ.finiteUniformizerValue (placePairEquiv v.1 hd hvd x).2.1.1 : ℂ)⁻¹ *
            RankinSelberg.spectralPoint (residueCard v.1) σ := by
      intro x
      obtain ⟨-, hu_e, hu_l, hu_r⟩ := hvI x.1 x.2.1
      have hval := pairCharacter_finiteUniformizerValue χ μ x.1 v.1 x.2.1 x.2.2 hu_e hvμ hu_l hu_r
        (placePairEquiv v.1 hd hvd x).1.1.1 (placePairEquiv v.1 hd hvd x).2.1.1
        (placePairEquiv_fst_asIdeal v.1 hd hvd x) (placePairEquiv_snd_asIdeal v.1 hd hvd x)
        (hvχ (placePairEquiv v.1 hd hvd x).1.1) (hvχ (placePairEquiv v.1 hd hvd x).2.1)
      have hq : residueCard x.2.1.1 = residueCard v.1 := by
        rw [residueCard_above v.1 x.2.1, x.2.2, pow_one]
      have hn₁ : ‖(χ.finiteUniformizerValue (placePairEquiv v.1 hd hvd x).1.1.1 : ℂ)‖ =
          (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-β) := by
        rw [hβ v.1 (placePairEquiv v.1 hd hvd x).1.1, (placePairEquiv v.1 hd hvd x).1.2, pow_one]
      have hn₂ : ‖(χ.finiteUniformizerValue (placePairEquiv v.1 hd hvd x).2.1.1 : ℂ)‖ =
          (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-β) := by
        rw [hβ v.1 (placePairEquiv v.1 hd hvd x).2.1, (placePairEquiv v.1 hd hvd x).2.2, pow_one]
      have hr0 : (Ideal.absNorm v.1.asIdeal : ℝ) ^ (-β) ≠ 0 := by
        rw [← hn₁]
        exact norm_ne_zero_iff.mpr (Units.ne_zero _)
      unfold primeTerm
      rw [hval, hq, unitaryPart_finiteUniformizerValue, unitaryPart_finiteUniformizerValue,
        hn₁, hn₂]
      exact twist_cancel hr0 _ _ _ _
    have hL : ∀ f : FinitePlacesAbove E' v.1 → ℂ,
        ∑ w ∈ Finset.univ.filter
            (fun w : FinitePlacesAbove E' v.1 => w.1.asIdeal.inertiaDeg (𝓞 E) = 1), f w =
          ∑ w : {w : FinitePlacesAbove E' v.1 // w.1.asIdeal.inertiaDeg (𝓞 E) = 1}, f w.1 :=
      fun f => Finset.sum_subtype _ (fun w => by simp) f
    have hR : ∀ (I : FactorIndex E E') (f : FinitePlacesAbove (Factor E E' I) v.1 → ℂ),
        ∑ u ∈ Finset.univ.filter
            (fun u : FinitePlacesAbove (Factor E E' I) v.1 => u.1.asIdeal.inertiaDeg (𝓞 E) = 1),
            f u =
          ∑ u : {u : FinitePlacesAbove (Factor E E' I) v.1 //
            u.1.asIdeal.inertiaDeg (𝓞 E) = 1}, f u.1 :=
      fun I f => Finset.sum_subtype _ (fun u => by simp) f
    have hsumeq := Fintype.sum_equiv (placePairEquiv v.1 hd hvd)
      (fun x => primeTerm (pairCharacter χ μ x.1) σ x.2.1.1)
      (fun p => heckeTwist μ v.1 * (χ.finiteUniformizerValue p.1.1.1 : ℂ) *
        (χ.finiteUniformizerValue p.2.1.1 : ℂ)⁻¹ *
        RankinSelberg.spectralPoint (residueCard v.1) σ) hpt
    calc heckeTwist μ v.1 *
          (∑ w ∈ Finset.univ.filter
            (fun w : FinitePlacesAbove E' v.1 => w.1.asIdeal.inertiaDeg (𝓞 E) = 1),
            (χ.finiteUniformizerValue w.1 : ℂ)) *
          (∑ w ∈ Finset.univ.filter
            (fun w : FinitePlacesAbove E' v.1 => w.1.asIdeal.inertiaDeg (𝓞 E) = 1),
            (χ.finiteUniformizerValue w.1 : ℂ)⁻¹) *
          RankinSelberg.spectralPoint (residueCard v.1) σ
        = ∑ p : {w : FinitePlacesAbove E' v.1 // w.1.asIdeal.inertiaDeg (𝓞 E) = 1} ×
            {w : FinitePlacesAbove E' v.1 // w.1.asIdeal.inertiaDeg (𝓞 E) = 1},
            heckeTwist μ v.1 * (χ.finiteUniformizerValue p.1.1.1 : ℂ) *
              (χ.finiteUniformizerValue p.2.1.1 : ℂ)⁻¹ *
              RankinSelberg.spectralPoint (residueCard v.1) σ := by
          rw [hL, hL, Fintype.sum_prod_type, mul_assoc (heckeTwist μ v.1), Fintype.sum_mul_sum,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          dsimp only
          ring
      _ = ∑ x : (Σ I : FactorIndex E E',
            {u : FinitePlacesAbove (Factor E E' I) v.1 // u.1.asIdeal.inertiaDeg (𝓞 E) = 1}),
            primeTerm (pairCharacter χ μ x.1) σ x.2.1.1 := hsumeq.symm
      _ = ∑ I : FactorIndex E E', ∑ u : {u : FinitePlacesAbove (Factor E E' I) v.1 //
            u.1.asIdeal.inertiaDeg (𝓞 E) = 1}, primeTerm (pairCharacter χ μ I) σ u.1.1 :=
          Fintype.sum_sigma _
      _ = _ := Finset.sum_congr rfl fun I _ =>
            (hR I fun u => primeTerm (pairCharacter χ μ I) σ u.1).symm
  -- comparison of the series with the prime sums of the factors
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ σ : ℝ, 1 < σ →
      Summable (fun x => term t t (heckeTwist μ) htS htS x σ) ∧
      ‖series t t (heckeTwist μ) htS htS σ - ∑ I : FactorIndex E E',
        HeckePrimeSum.primeSum (pairCharacter χ μ I) (placesOver (Factor E E' I) S) σ‖ ≤ B := by
    refine ⟨2 * (n : ℝ) ^ 2 * (∑' v : FinitePlace E, (residueCard v : ℝ) ^ (-2 : ℝ)) +
      (∑ I : FactorIndex E E', (Module.finrank E (Factor E E' I) : ℝ)) *
        ∑' v : FinitePlace E, (residueCard v : ℝ) ^ (-2 : ℝ), fun σ hσ => ?_⟩
    obtain ⟨hsum, hle⟩ := HeckePrimeSum.summable_and_norm_sub_le (sq_nonneg (n : ℝ)) hσ (hbound σ)
    refine ⟨hsum, ?_⟩
    have h0 : Summable fun v : {v : FinitePlace E // v ∉ S} =>
        term t t (heckeTwist μ) htS htS (v, 0) σ :=
      hsum.comp_injective fun a b h => (Prod.mk.inj h).1
    have hP := fun I : FactorIndex E E' =>
      primeSum_placesOver (pairCharacter χ μ I) (hψu I) S hσ
    have hsumI : (∑ I : FactorIndex E E',
        HeckePrimeSum.primeSum (pairCharacter χ μ I) (placesOver (Factor E E' I) S) σ) =
        ∑' v : {v : FinitePlace E // v ∉ S}, ∑ I : FactorIndex E E',
          ∑ u : FinitePlacesAbove (Factor E E' I) v.1, primeTerm (pairCharacter χ μ I) σ u.1 := by
      rw [Summable.tsum_finsetSum fun I _ => (hP I).1]
      exact Finset.sum_congr rfl fun I _ => (hP I).2
    have hq2s : Summable fun v : FinitePlace E => (residueCard v : ℝ) ^ (-2 : ℝ) :=
      HeckePrimeSum.summable_residueCard_rpow (by norm_num)
    have hdiff : ‖(∑ I : FactorIndex E E',
        HeckePrimeSum.primeSum (pairCharacter χ μ I) (placesOver (Factor E E' I) S) σ) -
        ∑' v : {v : FinitePlace E // v ∉ S}, term t t (heckeTwist μ) htS htS (v, 0) σ‖ ≤
        (∑ I : FactorIndex E E', (Module.finrank E (Factor E E' I) : ℝ)) *
          ∑' v : FinitePlace E, (residueCard v : ℝ) ^ (-2 : ℝ) := by
      rw [hsumI, ← Summable.tsum_sub (summable_sum fun I _ => (hP I).1) h0]
      have hb : ∀ v : {v : FinitePlace E // v ∉ S},
          ‖(∑ I : FactorIndex E E', ∑ u : FinitePlacesAbove (Factor E E' I) v.1,
              primeTerm (pairCharacter χ μ I) σ u.1) -
            term t t (heckeTwist μ) htS htS (v, 0) σ‖ ≤
          (∑ I : FactorIndex E E', (Module.finrank E (Factor E E' I) : ℝ)) *
            (residueCard v.1 : ℝ) ^ (-2 : ℝ) := by
        intro v
        rw [hkey σ v, ← Finset.sum_sub_distrib, Finset.sum_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ =>
          norm_sum_above_sub_le (pairCharacter χ μ I) (hψu I) v.1 hσ)
      refine (tsum_of_norm_bounded (((hq2s.subtype _).mul_left _).hasSum) hb).trans ?_
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun I _ => Nat.cast_nonneg _)
      exact Summable.tsum_subtype_le (fun v => (residueCard v : ℝ) ^ (-2 : ℝ)) _
        (fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _) hq2s
    have hser : series t t (heckeTwist μ) htS htS (σ : ℂ) =
        ∑' x, term t t (heckeTwist μ) htS htS x σ := rfl
    rw [hser]
    calc ‖(∑' x, term t t (heckeTwist μ) htS htS x σ) - ∑ I : FactorIndex E E',
          HeckePrimeSum.primeSum (pairCharacter χ μ I) (placesOver (Factor E E' I) S) σ‖
        = ‖((∑' x, term t t (heckeTwist μ) htS htS x σ) -
              ∑' v : {v : FinitePlace E // v ∉ S}, term t t (heckeTwist μ) htS htS (v, 0) σ) -
            ((∑ I : FactorIndex E E', HeckePrimeSum.primeSum (pairCharacter χ μ I)
                (placesOver (Factor E E' I) S) σ) -
              ∑' v : {v : FinitePlace E // v ∉ S},
                term t t (heckeTwist μ) htS htS (v, 0) σ)‖ := by
          congr 1
          ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hle hdiff)
  -- conclusion
  have hlim : Tendsto (fun σ : ℝ => (∑ I : FactorIndex E E',
      HeckePrimeSum.primeSum (pairCharacter χ μ I) (placesOver (Factor E E' I) S) σ) /
      (Real.log (1 / (σ - 1)) : ℂ)) (𝓝[>] 1) (𝓝 ((∑ I : FactorIndex E E', c I : ℕ) : ℂ)) := by
    rw [Nat.cast_sum]
    simp only [Finset.sum_div]
    exact tendsto_finsetSum _ fun I _ => hc I _ (hT I)
  refine ⟨fun σ hσ => (hB σ hσ).1, ∑ I : FactorIndex E E', c I, ?_⟩
  have hnorm : normalized t t (heckeTwist μ) htS htS = fun σ : ℝ =>
      series t t (heckeTwist μ) htS htS (σ : ℂ) / (Real.log (1 / (σ - 1)) : ℂ) := rfl
  rw [hnorm]
  refine HeckePrimeSum.tendsto_div_log_of_norm_sub_le B hlim ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (hB σ hσ).2

end Main

end WeakInductionPairLog

end Langlands.Global
