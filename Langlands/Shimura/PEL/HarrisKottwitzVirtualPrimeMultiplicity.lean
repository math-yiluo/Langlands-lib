import Langlands.Shimura.PEL.HarrisKottwitzVirtualPrimeProduct
import Langlands.AbelianVariety.FiniteField.WeilCMIntegralCounts
import WeilConjectures.Mathlib.NumberTheory.Padics.Complex

/-! # Integral CM multiplicities from cyclic norms -/

open NumberField IsDedekindDomain Langlands.Global WithZero
open scoped Classical TensorProduct

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal
open private primeEval from Langlands.Shimura.PEL.HarrisKottwitzVirtualPrimeProduct
open private Langlands.AbelianVariety.val_nat_prime from
  Langlands.AbelianVariety.FiniteField.WeilCMCountsProof

variable {M : Type} [Field M] [NumberField M] {p : ℕ} [hp : Fact p.Prime]
    (θ : ℂ →+* PadicAlgCl p) (w : HeightOneSpectrum (𝓞 M))

/-- The order of `X` weighted by the residue degree of the prime. -/
def primeMultiplicity (X : 𝓞 M) : ℕ :=
  multiplicity w.asIdeal (Ideal.span {X}) * w.asIdeal.inertiaDeg ℤ

private theorem harris_unit (i : M →+* ℂ) (hi : harrisPrime p θ i = w)
    (x : M) (hx : w.valuation M x = 1) : harrisValuation p θ (i x) = 1 := by
  have transfer (a : 𝓞 M) (ha : w.valuation M (algebraMap (𝓞 M) M a) = 1) :
      harrisValuation p θ (i (algebraMap (𝓞 M) M a)) = 1 := by
    have h := (w.valuation_eq_one_iff_notMem (K := M)).mp ha
    rw [← hi, harrisPrime_asIdeal, mem_embeddingIdeal] at h
    exact le_antisymm (valuation_embedding_le_one _ _ a) (le_of_not_gt h)
  obtain ⟨a, d, h | h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq x
  · have hd := (w.valuation_eq_one_iff_notMem (K := M)).mpr d.property
    have ha := congrArg (w.valuation M) h
    rw [map_mul, hx, hd, one_mul] at ha
    have h' := congrArg (fun y => harrisValuation p θ (i y)) h
    rwa [map_mul, map_mul, transfer d.val hd, transfer a ha.symm, mul_one] at h'
  · have hd := (w.valuation_eq_one_iff_notMem (K := M)).mpr d.property
    have ha := congrArg (w.valuation M) h
    rw [map_mul, hx, hd, one_mul] at ha
    have h' := congrArg (fun y => harrisValuation p θ (i y)) h
    rwa [map_mul, map_mul, transfer d.val hd, transfer a ha, mul_one] at h'

private theorem primeProduct_power {J : Type} [Field J] [CharZero J]
    (e : J →ₐ[ℚ] PadicAlgCl p) (hw : (p : 𝓞 M) ∈ w.asIdeal)
    (g : M) (s : ℕ) (X : 𝓞 M) (hX : X ≠ 0)
    (hg : w.valuation M (g ^ s) = w.valuation M X) :
    (PadicAlgCl.valued p).v (primeProduct θ w e ((1 : J) ⊗ₜ[ℚ] g)) ^ s =
      (PadicAlgCl.valued p).v p ^ primeMultiplicity w X := by
  let m := multiplicity w.asIdeal (Ideal.span {X})
  let d := w.asIdeal.ramificationIdx ℤ
  have hm : w.valuation M (g ^ s) = exp (-(m : ℤ)) := hg.trans
    ((w.valuation_of_algebraMap (K := M) X).trans (w.intValuation_eq_exp_neg_multiplicity hX))
  have he : w.valuation M ((g ^ s) ^ d / (p : M) ^ m) = 1 := by
    rw [map_div₀, map_pow, hm, map_pow, Langlands.AbelianVariety.val_nat_prime w hw, ← exp_nsmul, ← exp_nsmul]
    simp only [Int.nsmul_eq_mul, mul_neg, neg_mul, d, mul_comm (m : ℤ)]
    apply div_self
    exact exp_ne_zero
  let H := {i : M →+* ℂ // harrisPrime p θ i = w}
  have h (i : H) : ((PadicAlgCl.valued p).v (primeEval θ e i.val ((1 : J) ⊗ₜ[ℚ] g)) ^ s) ^ d =
      (PadicAlgCl.valued p).v p ^ m := by
    have hu := harris_unit θ w i.val i.property _ he
    rw [map_div₀, map_div₀, div_eq_one_iff_eq (by intro h; rw [h] at hu; simp at hu)] at hu
    change ((PadicAlgCl.valued p).v (e 1 * θ (i.val g)) ^ s) ^ d = _
    rw [map_one, one_mul]
    simpa only [map_pow, map_natCast, harrisValuation_apply] using hu
  apply (pow_left_inj₀ zero_le zero_le (Ideal.ramificationIdx_pos ℤ w.asIdeal).ne').mp
  change _ ^ d = _ ^ d
  rw [primeProduct, MonoidHom.finsetProd_apply, map_prod, ← Finset.prod_pow, ← Finset.prod_pow]
  refine (Finset.prod_congr rfl (fun i _ => h i)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
    Langlands.AbelianVariety.harrisPrimeCard M p θ w hw, ← pow_mul, ← pow_mul]
  unfold primeMultiplicity m d
  congr 1
  ring

variable {r : ℕ} (U : FrobeniusExtension.{0} p r)

private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

private theorem unramified_divides (z : U.field.Carrier) (a b : ℕ)
    (h : (PadicAlgCl.valued p).v (U.embedding z) ^ a = (PadicAlgCl.valued p).v p ^ b) : a ∣ b := by
  let T := U.localData
  have hle (x y : U.field.Carrier) (hy : y ≠ 0)
      (hxy : (PadicAlgCl.valued p).v (U.embedding x) ≤ (PadicAlgCl.valued p).v (U.embedding y)) :
      T.discreteValuation x ≤ T.discreteValuation y := by
    have hm : x / y ∈ T.Integers := by
      rw [U.mem_integers_iff, Valuation.mem_integer_iff, map_div₀, map_div₀]
      exact div_le_one_of_le₀ hxy zero_le
    have ht : T.discreteValuation (x / y) ≤ 1 := by
      let := T.topology
      let := T.valuativeRel
      let := T.localField
      let i := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt U.field.Carrier
      change i (ValuativeRel.valuation U.field.Carrier (x / y)) ≤ 1
      rw [← map_one i]
      exact i.strictMono.monotone hm
    rw [map_div₀, div_le_one₀ (lt_of_le_of_ne zero_le ((T.discreteValuation.ne_zero_iff).mpr hy).symm)] at ht
    exact ht
  have hp0 : (p : U.field.Carrier) ^ b ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have he : (PadicAlgCl.valued p).v (U.embedding (z ^ a)) =
      (PadicAlgCl.valued p).v (U.embedding ((p : U.field.Carrier) ^ b)) := by
    simpa only [map_pow, map_natCast] using h
  have hz : z ^ a ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at he
    exact ((Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ U.embedding.injective).mpr hp0)) he.symm
  have heq : T.ord (z ^ a) = T.ord ((p : U.field.Carrier) ^ b) :=
    congrArg (fun t => -WithZero.log t) (le_antisymm (hle _ _ hp0 he.le) (hle _ _ hz he.ge))
  rw [← zpow_natCast, ← zpow_natCast, T.ord_zpow, T.ord_zpow, ← T.ramificationIndex_cast,
    U.unramified, Nat.cast_one, mul_one] at heq
  exact Int.natCast_dvd_natCast.mp ⟨_, heq.symm⟩

/-- A cyclic norm gives exact division in the local CM count for every
integral element agreeing with a power of the norm up to a local unit. -/
theorem dvd_primeMultiplicity_of_cyclic [IsTotallyComplex M]
    (hw : (p : 𝓞 M) ∈ w.asIdeal) (g : M) (b : U.field.Carrier ⊗[ℚ] M)
    (hb : ((List.range r).map fun i => AlgebraInvolution.changeCoefficients
      ((U.frobenius.restrictScalars ℚ) ^ i).toAlgHom b).prod = (1 : U.field.Carrier) ⊗ₜ[ℚ] g)
    (s : ℕ) (X : 𝓞 M) (hX : X ≠ 0) (hg : w.valuation M (g ^ s) = w.valuation M X) :
    r * s ∣ primeMultiplicity w X := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringEquiv_complex p
  let θ := ι.symm.toRingHom
  obtain ⟨z, hz⟩ := primeProduct_cyclic θ w U g b hb
  apply unramified_divides U z
  rw [pow_mul, ← hz, primeProduct_power θ w _ hw g s X hX hg]

/-- A CM type with the prescribed normalized valuations for a Weil power of
a cyclic norm. The factor `t` may be any unit at the primes above `p`. -/
theorem exists_cmType_of_cyclic [IsCMField M]
    (g : M) (b : U.field.Carrier ⊗[ℚ] M)
    (hb : ((List.range r).map fun i => AlgebraInvolution.changeCoefficients
      ((U.frobenius.restrictScalars ℚ) ^ i).toAlgHom b).prod = (1 : U.field.Carrier) ⊗ₜ[ℚ] g)
    (s : ℕ) (hrs : 0 < r * s) (X : 𝓞 M) (t : M) (hg : g ^ s = (X : M) * t)
    (hxx : (X : M) * IsCMField.complexConj M X = (p : M) ^ (r * s))
    (ht : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (p : M) ≠ 1 → v.valuation M t = 1) :
    ∃ Φ : Langlands.Global.CMType M, ∀ v : HeightOneSpectrum (𝓞 M), (p : 𝓞 M) ∈ v.asIdeal →
      ∀ (c : ℕ) (y : M),
        (v.valuation M y) ^ (v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ) =
          (v.valuation M ((p : M) ^ c)) ^
            Nat.card {i : M →+* ℂ // i ∈ Φ ∧ harrisPrime p θ i = v} →
        (v.valuation M X) ^ c = (v.valuation M y) ^ (r * s) := by
  have hX : X ≠ 0 := by
    intro h
    subst X
    exact (pow_ne_zero (r * s) (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : M) ≠ 0))
      (by simpa using hxx.symm)
  have hd (v : HeightOneSpectrum (𝓞 M)) (hv : (p : 𝓞 M) ∈ v.asIdeal) :
      r * s ∣ primeMultiplicity v X := by
    apply dvd_primeMultiplicity_of_cyclic v U hv g b hb s X hX
    have hvp : v.valuation M (p : M) ≠ 1 := by
      simpa only [map_natCast] using ((v.valuation_lt_one_iff_mem (K := M) _).mpr hv).ne
    rw [hg, map_mul, ht v hvp, mul_one]
  obtain ⟨Φ, hΦ⟩ := Langlands.AbelianVariety.exists_cmType_of_integral_counts θ hrs X hxx hd
  refine ⟨Φ, fun v hv c y hy => (hΦ v hv).2 c y ?_⟩
  rwa [← (hΦ v hv).1]

end Langlands.Shimura.PEL.KottwitzPointCount
