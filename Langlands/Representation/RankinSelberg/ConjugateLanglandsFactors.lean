import Langlands.Representation.Classification.ConjugateLanglandsData
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof
import Langlands.Representation.RankinSelberg.ConjugateEpsilonFactors
import Langlands.Representation.RankinSelberg.EqualRankSwapFactors
import Langlands.Representation.RankinSelberg.LanglandsQuotientLFactorStatement
import Langlands.Representation.RankinSelberg.StableTwist.GammaCharacterChange
import Langlands.Representation.RankinSelberg.SupercuspidalLanglandsEpsilon
import Langlands.Representation.RankinSelberg.TwoBlockDominantEqualDuality
import Langlands.Representation.RankinSelberg.UniformRankOneTwistProof

/-! # Conjugation of the factors of Langlands quotients -/

noncomputable section

namespace Langlands.RankinSelberg

open Classification GeneralLinear HarmonicAnalysis MeasureTheory PadicField.TopologicalData
  Polynomial Whittaker

universe uF uV uW

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

section Quotients

variable {r t : ℕ}
  {π π' : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
  {σ σ' : SmoothRep.{0,uF,max uF uW} ℂ (GeneralLinear (t + 1) F.Carrier)}

/-- Conjugate and exchange two Langlands quotients and compare their L-polynomials
at the original additive character. -/
theorem langlandsPairLPolynomial_conjugate_swap
    (J : (ConjSpace.rep π.representation).Equiv π'.representation)
    (K : (ConjSpace.rep σ.representation).Equiv σ'.representation) {P P' : ℂ[X]}
    (h : IsLanglandsPairLPolynomial.{uF,uV,uW} F ψ ν.val π σ P)
    (h' : IsLanglandsPairLPolynomial.{uF,uW,uV} F ψ ν.val σ' π' P') :
    P' = P.map (starRingEnd ℂ) := by
  obtain ⟨⟨d, hd⟩, ⟨f, hf⟩, hdf⟩ := h
  have hd' : d.conj.IsLanglandsQuotient π' :=
    IsIrreducibleQuotient.of_targetEquiv hd.conj J
  have hf' : f.conj.IsLanglandsQuotient σ' :=
    IsIrreducibleQuotient.of_targetEquiv hf.conj K
  obtain ⟨A⟩ := d.standardModule_conj
  obtain ⟨B⟩ := f.standardModule_conj
  have hconj := (IsPadicSymmetricLPolynomial.congr_equiv A B).mp (hdf d f hd hf).conj
  have hsame := (Padic.isPadicSymmetricLPolynomial_characterChange F ψ (-1) ν.val _ _ _).mpr hconj
  have hswap := (Padic.isPadicSymmetricLPolynomial_comm F ψ ν.val _ _ _).mp hsame
  exact (h'.2.2 f.conj d.conj hf' hd').unique hswap

end Quotients

private theorem ord_neg_one : F.canonicalTopologicalData.ord (-1 : F.Carrier) = 0 := by
  have h := F.canonicalTopologicalData.ord_mul
    (x := (-1 : F.Carrier)) (y := (-1 : F.Carrier)) (by simp) (by simp)
  rw [neg_mul_neg, one_mul, F.canonicalTopologicalData.ord_one] at h
  omega

private theorem normalizedAbs_neg_one : F.canonicalTopologicalData.normalizedAbs (-1 : F.Carrier) = 1 := by
  rw [F.canonicalTopologicalData.normalizedAbs_of_ne_zero (by simp), ord_neg_one F,
    neg_zero, zpow_zero]

private theorem scale_neg_one_twice : (ψ.scale (-1)).scale (-1) = ψ := by
  rw [UnitaryAdditiveCharacter.scale_scale, neg_mul_neg, one_mul, UnitaryAdditiveCharacter.scale_one]

section GenericFactors

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

private theorem equalRankWhittakerTypes {r : ℕ}
    {π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V}
    {σ : Representation ℂ (GeneralLinear (r + 1) F.Carrier) W}
    (hi : π.IsIrreducible) (ha : IsAdmissible π)
    (hi' : σ.IsIrreducible) (ha' : IsAdmissible σ) {e : ℂˣ × ℤ}
    (he : IsPadicPairEpsilonFactor F ψ ν.val π σ e) :
    IsOfWhittakerType r (standardCharacter ψ r) π ∧
      IsOfWhittakerType r (standardCharacter ψ r) σ := by
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let := borel (GeneralLinear (r + 1) F.Carrier)
  let : BorelSpace (GeneralLinear (r + 1) F.Carrier) := ⟨rfl⟩
  let := borel (upperUnipotent (r + 1) F.Carrier)
  let : BorelSpace (upperUnipotent (r + 1) F.Carrier) := ⟨rfl⟩
  let := borel (LeftUnipotentQuotient r F.Carrier)
  change IsPairEpsilonFactor _ ψ _ ν.val π σ e at he
  rw [isPairEpsilonFactor_self] at he
  obtain ⟨_, hℓ, ⟨ℓ', hℓ'⟩, _⟩ := he
  exact ⟨isOfWhittakerType_of_isGeneric F ⟨hi, ha, hℓ⟩,
    isOfWhittakerType_of_isGeneric F ⟨hi', ha', negOneStandardFunctional ψ σ ℓ',
      negOneStandardFunctional_ne_zero ψ σ hℓ'⟩⟩

private theorem symmetricEpsilon_swap {r t : ℕ}
    {π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V}
    {σ : Representation ℂ (GeneralLinear (t + 1) F.Carrier) W}
    (hi : π.IsIrreducible) (ha : IsAdmissible π)
    (hi' : σ.IsIrreducible) (ha' : IsAdmissible σ) {e : ℂˣ × ℤ}
    (h : IsPadicSymmetricEpsilonFactor F ψ ν.val π σ e) :
    IsPadicSymmetricEpsilonFactor F ψ ν.val σ π e := by
  rcases lt_trichotomy t r with hlt | heq | hgt
  · exact (isPadicSymmetricEpsilonFactor_of_lt hlt).mpr
      ((isPadicSymmetricEpsilonFactor_of_le hlt.le).mp h)
  · subst t
    rw [isPadicSymmetricEpsilonFactor_of_le (Nat.le_refl r)] at h ⊢
    obtain ⟨hπ, hσ⟩ := equalRankWhittakerTypes F ψ ν hi ha hi' ha' h
    exact (isPadicPairEpsilonFactor_swap_equalRank F ψ ν.val π σ hπ hσ e).mp h
  · exact (isPadicSymmetricEpsilonFactor_of_le hgt.le).mpr
      ((isPadicSymmetricEpsilonFactor_of_lt hgt).mp h)

private theorem conjugate_rankEpsilon_compare {n t : ℕ}
    {π : Representation ℂ (GeneralLinear n F.Carrier) V}
    {σ : Representation ℂ (GeneralLinear t F.Carrier) W}
    (hi : (ConjSpace.rep π).IsIrreducible) (ha : IsAdmissible (ConjSpace.rep π))
    (hi' : (ConjSpace.rep σ).IsIrreducible) (ha' : IsAdmissible (ConjSpace.rep σ))
    {ω ω' : F.Carrierˣ →* ℂˣ}
    (hc : HasGLCentralCharacter F.Carrier n (ConjSpace.rep π) ω)
    (hc' : HasGLCentralCharacter F.Carrier t (ConjSpace.rep σ) ω') {e e' : ℂˣ × ℤ}
    (h : IsPadicRankEpsilonFactor F ψ ν.val π σ e)
    (h' : IsPadicRankEpsilonFactor F ψ ν.val (ConjSpace.rep σ) (ConjSpace.rep π) e') :
    e'.2 = e.2 ∧
      (e'.1 : ℂ) = (ω (-1) : ℂ) ^ t * (ω' (-1) : ℂ) ^ n * starRingEnd ℂ (e.1 : ℂ) := by
  match n, t with
  | n + 1, t + 1 =>
    let ψneg := ψ.scale (-1)
    let νneg := DominantRankTransport.negatedSelfDualHaar F ψ ν
    let νrestored := DominantRankTransport.negatedSelfDualHaar F ψneg νneg
    have he : IsPadicSymmetricEpsilonFactor F ψ ν.val π σ e := h
    obtain ⟨e₀, he₀, hm, hc₀⟩ := exists_isPadicSymmetricEpsilonFactor_characterChange
      (ConjSpace.rep π) (ConjSpace.rep σ) ω ω' hi ha hi' ha' hc hc' ψneg νneg (-1) νrestored
      (conjUnit e.1, e.2) he.conj
    change IsPadicSymmetricEpsilonFactor F ((ψ.scale (-1)).scale (-1)) ν.val
      (ConjSpace.rep π) (ConjSpace.rep σ) e₀ at he₀
    rw [scale_neg_one_twice F ψ] at he₀
    have he' : IsPadicSymmetricEpsilonFactor F ψ ν.val (ConjSpace.rep σ) (ConjSpace.rep π) e' := h'
    have heq := he'.unique
      (symmetricEpsilon_swap F ψ ν hi ha hi' ha' he₀)
    rw [heq]
    constructor
    · simpa only [Units.val_neg, Units.val_one, ord_neg_one F, mul_zero, add_zero] using hm
    · simp only [Units.val_neg, Units.val_one, normalizedAbs_neg_one F,
        Complex.ofReal_one, Complex.one_cpow, mul_one, conjUnit_val] at hc₀
      rw [hc₀]
      ac_rfl
  | 0, _ + 1 => exact False.elim h
  | _ + 1, 0 => exact False.elim h
  | 0, 0 => exact False.elim h

end GenericFactors

private theorem exists_block_centralCharacter {n : ℕ} (hn : 0 < n)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GeneralLinear n F.Carrier) V}
    (hi : π.IsIrreducible) (ha : IsAdmissible π) :
    ∃ ω : F.Carrierˣ →* ℂˣ, HasGLCentralCharacter F.Carrier n π ω := by
  cases n with
  | zero => omega
  | succ n => exact UniformRankOneTwist.exists_hasGLCentralCharacter F π ha hi

private theorem centralCharacter_product_at_neg_one {n : ℕ}
    {d : SquareIntegrableLanglandsDatum.{uV,uF} F.canonicalTopologicalData n}
    {π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)}
    (h : d.IsLanglandsQuotient π) {ω : Fin d.shape.length → F.Carrierˣ →* ℂˣ}
    (hω : ∀ i, HasGLCentralCharacter F.Carrier (d.shape.size i) (d.blocks i).representation (ω i))
    {c : ℂ} (hc : ∀ v, π.representation (-1) v = c • v) :
    (∏ i, (ω i (-1) : ℂ)) = c := by
  have hind : HasScalarCharacter d.induced.representation GeneralLinear.scalar (∏ i, ω i) :=
    F.canonicalTopologicalData.hasScalarCharacter_normalizedProductInduced d.shape hω
  obtain ⟨hπ, q, hq⟩ := h
  have := hπ
  have : Nontrivial π := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F.Carrier))
    π.representation.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : π)
  have he := hind.of_surjective q hq (-1) v
  have hs : GeneralLinear.scalar (-1 : F.Carrierˣ) = (-1 : GeneralLinear n F.Carrier) := by
    apply Units.ext
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_one, map_neg, map_one]
  apply smul_left_injective ℂ hv
  rw [hs, hc v, MonoidHom.finsetProd_apply, Units.coe_prod] at he
  exact he.symm

private theorem epsilonFactorProduct_conjugate_swap {ι κ : Type*} [Fintype ι] [Fintype κ]
    {m : ι → ℕ} {n : κ → ℕ} {x : ι → ℂ} {y : κ → ℂ}
    {a : ι → κ → ℂˣ × ℤ} {b : κ → ι → ℂˣ × ℤ}
    (hm : ∀ i j, (b j i).2 = (a i j).2)
    (hc : ∀ i j, ((b j i).1 : ℂ) = x i ^ n j * y j ^ m i * starRingEnd ℂ ((a i j).1 : ℂ)) :
    (epsilonFactorProduct b).2 = (epsilonFactorProduct a).2 ∧
      ((epsilonFactorProduct b).1 : ℂ) =
        (∏ i, x i) ^ (∑ j, n j) * (∏ j, y j) ^ (∑ i, m i) *
          starRingEnd ℂ ((epsilonFactorProduct a).1 : ℂ) := by
  constructor
  · simp only [epsilonFactorProduct, hm]
    exact Finset.sum_comm
  · simp only [epsilonFactorProduct, Units.coe_prod, hc, Finset.prod_mul_distrib, map_prod]
    have hx : (∏ j, ∏ i, x i ^ n j) = (∏ i, x i) ^ (∑ j, n j) := by
      rw [Finset.prod_comm]
      simp only [Finset.prod_pow_eq_pow_sum, Finset.prod_pow]
    have hy : (∏ j, ∏ i, y j ^ m i) = (∏ j, y j) ^ (∑ i, m i) := by
      simp only [Finset.prod_pow_eq_pow_sum, Finset.prod_pow]
    rw [hx, hy]
    congr 1
    exact Finset.prod_comm

section Quotients

variable {r t : ℕ}
  {π π' : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (r + 1) F.Carrier)}
  {σ σ' : SmoothRep.{0,uF,max uF uW} ℂ (GeneralLinear (t + 1) F.Carrier)}

/-- The two conjugate quotient data give the epsilon comparison at the original
character. The correction uses the scalar actions on the two conjugate quotients. -/
theorem langlandsPairEpsilonFactor_conjugate_swap
    (J : (ConjSpace.rep π.representation).Equiv π'.representation)
    (K : (ConjSpace.rep σ.representation).Equiv σ'.representation)
    {c c' : ℂ} (hc : ∀ v, π'.representation (-1) v = c • v)
    (hc' : ∀ v, σ'.representation (-1) v = c' • v) {e e' : ℂˣ × ℤ}
    (h : IsLanglandsPairEpsilonFactor.{uF,uV,uW} F ψ ν.val π σ e)
    (h' : IsLanglandsPairEpsilonFactor.{uF,uW,uV} F ψ ν.val σ' π' e') :
    e'.2 = e.2 ∧ (e'.1 : ℂ) = c ^ (t + 1) * c' ^ (r + 1) * starRingEnd ℂ (e.1 : ℂ) := by
  obtain ⟨⟨d, hd⟩, ⟨f, hf⟩, hdf⟩ := h
  have hd' : d.conj.IsLanglandsQuotient π' :=
    IsIrreducibleQuotient.of_targetEquiv hd.conj J
  have hf' : f.conj.IsLanglandsQuotient σ' :=
    IsIrreducibleQuotient.of_targetEquiv hf.conj K
  obtain ⟨a, ha, rfl⟩ := hdf d f hd hf
  obtain ⟨b, hb, rfl⟩ := h'.2.2 f.conj d.conj hf' hd'
  have had := fun i => (d.conj.essentiallySquareIntegrable i).isAdmissible
  have haf := fun j => (f.conj.essentiallySquareIntegrable j).isAdmissible
  choose ω hω using fun i => exists_block_centralCharacter F (d.shape.positive i)
    (d.conj.irreducible i) (had i)
  choose ω' hω' using fun j => exists_block_centralCharacter F (f.shape.positive j)
    (f.conj.irreducible j) (haf j)
  have hblock (i : Fin d.shape.length) (j : Fin f.shape.length) :=
    conjugate_rankEpsilon_compare F ψ ν (d.conj.irreducible i) (had i)
      (f.conj.irreducible j) (haf j) (hω i) (hω' j) (ha i j) (hb j i)
  have hprod := epsilonFactorProduct_conjugate_swap
    (fun i j => (hblock i j).1) (fun i j => (hblock i j).2)
  have hcd : (∏ i : Fin d.shape.length, (ω i (-1) : ℂ)) = c :=
    centralCharacter_product_at_neg_one F hd' hω hc
  have hcf : (∏ j : Fin f.shape.length, (ω' j (-1) : ℂ)) = c' :=
    centralCharacter_product_at_neg_one F hf' hω' hc'
  rw [hcd, hcf, d.shape.sum_eq, f.shape.sum_eq] at hprod
  exact hprod

end Quotients

end Langlands.RankinSelberg
