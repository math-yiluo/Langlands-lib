import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateValuations
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateLatticeProof
import Langlands.Shimura.Unitary.HarrisCMTypePrimes

/-! # Finite valuations of the rational entry of a virtual reference -/

open IsDedekindDomain NumberField Langlands.Global
open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open _root_.Polynomial PrimeLocalIntegers

private theorem transport_equation {J F A M : Type} [Field J] [Algebra ℚ J]
    [Field F] [Algebra ℚ F] [Ring A] [Algebra ℚ A] [Nontrivial A]
    [Field M] [NumberField M] (ι : M →ₐ[ℚ] A) (g : M) (φ : M →+* F)
    (e : J →ₐ[ℚ] F) (N : J ⊗[ℚ] A) (u : (F ⊗[ℚ] A)ˣ)
    (h : u.val * AlgebraInvolution.changeCoefficients e N * (u⁻¹).val =
      (1 : F) ⊗ₜ[ℚ] ι g) (O : Subring J) (q : Polynomial O)
    (hq : q.eval₂ ((algebraMap J (J ⊗[ℚ] A)).comp O.subtype) N = 0) :
    q.eval₂ (e.toRingHom.comp O.subtype) (φ g) = 0 := by
  let l := (φ.toRatAlgHom.toLinearMap.comp ι.toLinearMap.leftInverse).liftBaseChange F
  let T := AlgebraInvolution.changeCoefficients (A := A) e
  let j := (algebraMap J (J ⊗[ℚ] A)).comp O.subtype
  have power (i : ℕ) : l (u.val * T (N ^ i) * (u⁻¹).val) = φ g ^ i := by
    rw [map_pow, ← Units.conj_pow]
    change l ((u.val * AlgebraInvolution.changeCoefficients e N * (u⁻¹).val) ^ i) = _
    rw [h, Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow, ← map_pow]
    unfold l
    rw [LinearMap.liftBaseChange_one_tmul, LinearMap.comp_apply]
    exact congrArg φ (LinearMap.leftInverse_apply_of_inj (f := ι.toLinearMap)
      (LinearMap.ker_eq_bot.mpr ι.injective) (g ^ i))
  have heval (a : Polynomial O) : l (u.val * T (a.eval₂ j N) * (u⁻¹).val) =
      a.eval₂ (e.toRingHom.comp O.subtype) (φ g) := by
    induction a using Polynomial.induction_on' with
    | add a b ha hb => rw [eval₂_add, map_add, mul_add, add_mul, map_add, ha, hb, eval₂_add]
    | monomial i c =>
      rw [eval₂_monomial, map_mul T, eval₂_monomial]
      have hc : T (j c) = algebraMap F (F ⊗[ℚ] A) (e c.val) :=
        AlgebraInvolution.changeCoefficients_scalar e c.val
      rw [hc, ← mul_assoc, ← Algebra.commutes, mul_assoc, mul_assoc, ← mul_assoc u.val,
        ← Algebra.smul_def,
        map_smul, power]
      rfl
  rw [← heval]
  change q.eval₂ j N = 0 at hq
  rw [hq, map_zero, mul_zero, zero_mul, map_zero]

variable {M : Type} [Field M] [NumberField M] {p : ℕ} [Fact p.Prime]

private theorem valuation_of_embeddings (g : M)
    (h : ∀ φ : M →+* PadicAlgCl p, φ g ∈ geometricIntegers p)
    (v : HeightOneSpectrum (𝓞 M)) (hp : (p : 𝓞 M) ∈ v.asIdeal) : v.valuation M g ≤ 1 := by
  let ν := (PadicAlgCl.valued p).v
  have hν : ν p < 1 := by
    rw [show ν p = _ from PadicAlgCl.valuation_p p]
    have h1 : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact (div_lt_one (zero_lt_one.trans h1)).mpr h1
  obtain ⟨φ, he⟩ := exists_embedding_of_natCast_mem ν Fact.out hν v.asIdeal hp
  obtain ⟨a, d, hgd | hga⟩ := v.exists_primeCompl_mul_eq_or_mul_eq g
  · have hd := (v.valuation_eq_one_iff_notMem (K := M)).mpr d.property
    have hl := v.valuation_le_one (K := M) a
    change v.valuation M (algebraMap (𝓞 M) M a) ≤ 1 at hl
    rw [← hgd, map_mul, hd, mul_one] at hl
    exact hl
  · have ha : a ∉ v.asIdeal := by
      intro ha
      rw [he, mem_embeddingIdeal] at ha
      apply d.property
      apply (congrArg (fun I : Ideal (𝓞 M) => d.val ∈ I) he).mpr
      rw [mem_embeddingIdeal, ← hga, map_mul, map_mul]
      exact mul_lt_of_le_one_of_lt (show ν (φ g) ≤ 1 from h φ) ha
    have hval := congrArg (v.valuation M) hga
    rw [map_mul, (v.valuation_eq_one_iff_notMem (K := M)).mpr ha, mul_one,
      (v.valuation_eq_one_iff_notMem (K := M)).mpr d.property] at hval
    exact hval.le

private theorem valuation_unit (v : HeightOneSpectrum (𝓞 M)) (hp : (p : 𝓞 M) ∈ v.asIdeal)
    (u : (PrimeLocalIntegers p)ˣ) :
    v.valuation M (algebraMap ℚ M (toRat p u)) = 1 := by
  let R := (v.valuation M).integer
  have hR := Valuation.integer.integers (v.valuation M)
  have hinv (n : ℕ) (hn : n.Coprime p) : IsUnit (n : R) := by
    have hc : IsCoprime (p : 𝓞 M) (n : 𝓞 M) := by
      simpa only [map_natCast] using hn.symm.isCoprime.map (Int.castRingHom (𝓞 M))
    have hv := (v.valuation_eq_one_iff_notMem (K := M)).mpr
      (Ideal.IsPrime.notMem_of_isCoprime_of_mem hc hp)
    apply hR.isUnit_of_one'
    simpa only [map_natCast] using hv
  let f : PrimeLocalIntegers p →+* R := PrimeLocalIntegers.lift hinv
  have h := PrimeLocalIntegers.ringHom_ext ((algebraMap ℚ M).comp (toRat p))
    ((algebraMap R M).comp f)
  exact (congrArg (v.valuation M) (RingHom.congr_fun h u.val)).trans
    (hR.one_of_isUnit (u.isUnit.map f))

/-- Transport the integral polynomial from a virtual lattice to all embeddings
of a field containing the rational entry, and evaluate the multiplier. -/
theorem virtualReferenceValuations
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {p : ℕ} [Fact p.Prime] {r : ℕ} (U : FrobeniusExtension.{0} p r)
    (γ : D.rationalInvolution.similitudes) (M : Type) [Field M] [NumberField M]
    (ι : M →ₐ[ℚ] A) (g : M) : VirtualReferenceValuationsStatement D U γ M ι g := by
  rintro ⟨-, -, -, ⟨u, hu, -⟩, δ, hΛ, hm⟩ hg v hv
  have hp : (p : 𝓞 M) ∈ v.asIdeal := by
    by_contra hn
    apply hv
    simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K := M)).mpr hn
  constructor
  · apply valuation_of_embeddings g _ v hp
    intro φ
    let t := KottwitzTriple.mk (D := D) (p := p) γ 1 δ
    obtain ⟨q, hq, hz⟩ := (virtualLatticeNorm D U t).2 hΛ
    obtain ⟨x, hx⟩ := isConj_iff.mp hm.symm
    let e := U.embedding.restrictScalars ℚ
    let N := (t.norm (U.frobenius.restrictScalars ℚ) r).val.1.val
    let f : virtualIntegers U →+* geometricIntegers p :=
      (e.toRingHom.comp (virtualIntegers U).subtype).codRestrict _ (fun z => z.property)
    apply (Valuation.integer.integers (PadicAlgCl.valued p).v).mem_of_integral
    refine ⟨q.map f, hq.map f, ?_⟩
    rw [eval₂_map]
    have : IsSimpleRing A := D.simple
    refine transport_equation ι g φ e N x.val.1 ?_ (virtualIntegers U) q hz
    rw [hg]
    exact congrArg (fun y => y.val.1.val) hx
  · rw [hu]
    change v.valuation M (algebraMap ℚ M ((p : ℚ) ^ r * toRat p u)) = _
    rw [map_mul, map_pow, map_natCast, map_mul, valuation_unit v hp u, mul_one, map_pow]

end Langlands.Shimura.PEL.KottwitzPointCount
