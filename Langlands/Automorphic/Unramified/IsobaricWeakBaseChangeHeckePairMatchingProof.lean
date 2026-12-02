import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeHeckePairMatchingStatement
import Langlands.Automorphic.Unramified.IsobaricArithmeticSpectralTransport
import Langlands.Automorphic.Unramified.IsobaricSpectralUniqueness
import Langlands.Automorphic.ContragredientSphericalSpectrum
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.Global.Factors.HeckeFiniteRamification
import Mathlib.FieldTheory.KummerExtension

/-! # Euler matching of pairs with a Hecke character under isobaric weak base change -/

noncomputable section

set_option autoImplicit false

universe uF uE uP uQ uI uV uW

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Filter Polynomial
open Langlands.Automorphic Langlands.Global.AdelicFunctoriality Langlands.RankinSelberg
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.Global.FunctionalEquationComparison
open Langlands.Unramified
open scoped NumberField

private def eulerValue (a : Multiset ℂˣ) (x : ℂ) : ℂ :=
  (a.map fun α : ℂˣ => 1 - (α : ℂ) * x).prod

private theorem prod_primitiveRoot {ζ : ℂˣ} {f : ℕ} (hζ : IsPrimitiveRoot ζ f)
    (hf : 0 < f) (x : ℂ) :
    (∏ j : Fin f, (1 - (ζ : ℂ) ^ (j : ℕ) * x)) = 1 - x ^ f := by
  have hζC := IsPrimitiveRoot.coe_units_iff.mpr hζ
  have h := congrArg (Polynomial.eval (1 : ℂ)) (X_pow_sub_C_eq_prod hζC hf (α := x) rfl)
  rw [Fin.prod_univ_eq_prod_range (fun j => 1 - (ζ : ℂ) ^ j * x) f]
  simpa only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod] using h.symm

private theorem prod_primitiveRoot_repeated {ζ : ℂˣ} {f : ℕ} (hζ : IsPrimitiveRoot ζ f)
    (hf : 0 < f) (g : ℕ) (x : ℂ) :
    (∏ j : Fin (g * f), (1 - (ζ : ℂ) ^ (j : ℕ) * x)) = (1 - x ^ f) ^ g := by
  let term (j : Fin (g * f)) := 1 - (ζ : ℂ) ^ (j : ℕ) * x
  have hζC := IsPrimitiveRoot.coe_units_iff.mpr hζ
  change (∏ j, term j) = _
  rw [← finProdFinEquiv.prod_comp term, Fintype.prod_prod_type]
  have hterm (i : Fin g) (j : Fin f) :
      term (finProdFinEquiv (i, j)) = 1 - (ζ : ℂ) ^ (j : ℕ) * x := by
    change 1 - (ζ : ℂ) ^ ((j : ℕ) + f * (i : ℕ)) * x = _
    rw [pow_add, pow_mul, hζC.pow_eq_one, one_pow, mul_one]
  simp_rw [hterm, prod_primitiveRoot hζ hf x, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem prod_eulerValue {ζ : ℂˣ} {f : ℕ} (hζ : IsPrimitiveRoot ζ f)
    (hf : 0 < f) (g : ℕ) (a : Multiset ℂˣ) (x : ℂ) :
    (∏ j : Fin (g * f), eulerValue a ((ζ : ℂ) ^ (j : ℕ) * x)) =
      eulerValue (a.map (· ^ f)) (x ^ f) ^ g := by
  calc
    _ = (a.map fun α : ℂˣ =>
        ∏ j : Fin (g * f), (1 - (ζ : ℂ) ^ (j : ℕ) * ((α : ℂ) * x))).prod := by
      have hcomm (j : Fin (g * f)) (α : ℂˣ) :
          (α : ℂ) * ((ζ : ℂ) ^ (j : ℕ) * x) = (ζ : ℂ) ^ (j : ℕ) * ((α : ℂ) * x) :=
        mul_left_comm _ _ _
      simp only [eulerValue, Finset.prod_eq_multiset_prod, hcomm]
      exact Multiset.prod_map_prod_map _ _
    _ = _ := by
      simp only [prod_primitiveRoot_repeated hζ hf, Multiset.prod_map_pow, eulerValue,
        Multiset.map_map, Function.comp_apply, mul_pow, Units.val_pow_eq_pow_val]

private theorem eulerValue_sum {I : Type*} [Fintype I] (b : I → Multiset ℂˣ) (x : ℂ) :
    eulerValue (∑ i, b i) x = ∏ i, eulerValue (b i) x := by
  let φ := Multiset.mapAddMonoidHom (fun α : ℂˣ => 1 - (α : ℂ) * x)
  change (φ (∑ i, b i)).prod = ∏ i, (φ (b i)).prod
  rw [map_sum, Multiset.prod_sum]

private theorem eulerValue_matching {J I : Type*} [Fintype J] [Fintype I]
    {n f : ℕ} (hn : n = Fintype.card J * f) {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ f)
    (hf : 0 < f) (a : Multiset ℂˣ) (b : J → I → Multiset ℂˣ)
    (hb : ∀ w, (∑ i, b w i) = a.map (· ^ f)) (x : ℂ) :
    (∏ j : Fin n, (eulerValue a ((ζ : ℂ) ^ (j : ℕ) * x))⁻¹) =
      ∏ w, ∏ i, (eulerValue (b w i) (x ^ f))⁻¹ := by
  subst n
  rw [Finset.prod_inv_distrib, prod_eulerValue hζ hf]
  have hw (w : J) : (∏ i, (eulerValue (b w i) (x ^ f))⁻¹) =
      (eulerValue (a.map (· ^ f)) (x ^ f))⁻¹ := by
    rw [Finset.prod_inv_distrib, ← eulerValue_sum, hb w]
  simp only [hw, Finset.prod_const, Finset.card_univ, inv_pow]

private theorem actual_spectra_of_weakBaseChange
    {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    {I : Type uI} [Fintype I] {r : ℕ} {m : I → ℕ}
    {S : CuspidalOperatorRealization F r} {T : ∀ i, CuspidalOperatorRealization E (m i)}
    (P : CuspidalSpectralPresentation.{uF,uP} S)
    (Q : ∀ i, CuspidalSpectralPresentation.{uE,uQ} (T i))
    (hBC : IsobaricData.IsWeakBaseChangeOf.{uF,uE,uV,uW}
      (Finset.univ.val.map fun i => PositiveRankCuspidalClass.ofFixedRank (T i).isoClass)
      (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass))) :
    ∀ᶠ v : FinitePlace F in cofinite,
      ∃ (hv : v ∉ P.exceptional)
        (hw : ∀ (w : FinitePlacesAbove E v) (i : I), w.1 ∉ (Q i).exceptional),
        ∀ w : FinitePlacesAbove E v,
          (∑ i, ((Q i).spectralSystem.eigenvalues w.1 (hw w i) : Multiset ℂˣ)) =
            (P.spectralSystem.eigenvalues v hv : Multiset ℂˣ).map
              (· ^ w.1.asIdeal.inertiaDeg (𝓞 F)) := by
  obtain ⟨h, s, t, hs, ht, hpow⟩ := hBC
  obtain ⟨s₀, hs₀, hs₀s⟩ := hs.exists_ofCuspidal
  have hLower : s.SameEulerPolynomials P.spectralSystem := hs₀s.symm.trans <|
    Eventually.of_forall fun v hv hv' => congrArg Eigenvalues.eulerPolynomial
      (IsoClass.HasSpectralSystem.eigenvalues_eq hs₀ ⟨S, P, rfl, rfl⟩ v hv hv')
  let D : IsobaricData E :=
    Finset.univ.val.map fun i => PositiveRankCuspidalClass.ofFixedRank (T i).isoClass
  let b i := (Q i).spectralSystem
  let upperSum := SpectralSystem.finiteSum b
  have hRank : (∑ i, (m i + 1)) = D.rank := by
    dsimp only [D]
    rw [IsobaricData.rank_eq_sum, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let σ j := PositiveRankCuspidalClass.ofFixedRank (T (e j)).isoClass
  have hEnum : Finset.univ.val.map σ = D := by
    change Finset.univ.val.map
      ((fun i => PositiveRankCuspidalClass.ofFixedRank (T i).isoClass) ∘ e) = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  let upper : SpectralSystem (FinitePlace E) D.rank := hRank ▸ upperSum
  have hActual : D.HasSpectralSystem.{uE,uQ} upper := by
    refine ⟨Fintype.card I, σ, hEnum, fun j => b (e j),
      fun j => ⟨T (e j), Q (e j), rfl, rfl⟩, Eventually.of_forall fun w hx hy => ?_⟩
    have hy' : w ∉ upperSum.exceptional := by
      simpa only [upper, SpectralSystem.exceptional_eqRec] using hy
    calc
      _ = ∏ j : Fin (Fintype.card I), (b (e j)).eulerPolynomial w
          (SpectralSystem.not_mem_exceptional b w hy' (e j)) :=
        SpectralSystem.finiteSum_eulerPolynomial (fun j => b (e j)) w hx
      _ = ∏ i : I, (b i).eulerPolynomial w (SpectralSystem.not_mem_exceptional b w hy' i) :=
        e.prod_comp (fun i => (b i).eulerPolynomial w (SpectralSystem.not_mem_exceptional b w hy' i))
      _ = upperSum.eulerPolynomial w hy' := (SpectralSystem.finiteSum_eulerPolynomial b w hy').symm
      _ = _ := (SpectralSystem.eulerPolynomial_eqRec hRank upperSum w hy hy').symm
  have hRank' : (∑ i, (m i + 1)) = r + 1 := hRank.trans h
  let upperCast : SpectralSystem (FinitePlace E) (r + 1) := hRank' ▸ upperSum
  have hR : D.rank = r + 1 := h
  have hWitness : (hR ▸ t : SpectralSystem (FinitePlace E) (r + 1)).SameEulerPolynomials t :=
    Eventually.of_forall fun w hx hy => SpectralSystem.eulerPolynomial_eqRec hR t w hx hy
  have hCast : upper.SameEulerPolynomials upperCast := by
    refine Eventually.of_forall fun w hx hy => ?_
    have hw : w ∉ upperSum.exceptional := by
      simpa only [upper, SpectralSystem.exceptional_eqRec] using hx
    exact (SpectralSystem.eulerPolynomial_eqRec hRank upperSum w hx hw).trans
      (SpectralSystem.eulerPolynomial_eqRec hRank' upperSum w hy hw).symm
  have hUpper := hWitness.trans ((ht.sameEulerPolynomials hActual).trans hCast)
  have hBC' := hpow.of_sameEulerPolynomials hLower hUpper
  filter_upwards [hBC'] with v hv
  obtain ⟨hP, hQ, -, hValues⟩ := hv
  have hw (w : FinitePlacesAbove E v) : w.1 ∉ SpectralSystem.familyExceptional b := by
    simpa only [upperCast, SpectralSystem.exceptional_eqRec, upperSum, SpectralSystem.finiteSum]
      using hQ w
  refine ⟨hP, fun w i => SpectralSystem.not_mem_exceptional b w.1 (hw w) i, fun w => ?_⟩
  calc
    _ = (upperSum.eigenvalues w.1 (hw w) : Multiset ℂˣ) := rfl
    _ = (upperCast.eigenvalues w.1 (hQ w) : Multiset ℂˣ) :=
      (SpectralSystem.coe_eigenvalues_eqRec hRank' upperSum w.1 (hQ w) (hw w)).symm
    _ = _ := congrArg (fun a : Eigenvalues (r + 1) => (a : Multiset ℂˣ)) (hValues w)

private theorem eval_pairEulerPolynomial_rankOne {n : ℕ} (a : Eigenvalues n) (β : ℂˣ) (x : ℂ) :
    (pairEulerPolynomial a (Eigenvalues.ofTuple (fun _ : Fin 1 => β))).eval x =
      eulerValue (a : Multiset ℂˣ) ((β : ℂ) * x) := by
  obtain ⟨z, rfl⟩ := Eigenvalues.ofTuple_surjective n a
  rw [pairEulerPolynomial_ofTuple]
  simp only [Fin.prod_univ_one, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_assoc]
  change _ = ((List.ofFn z : Multiset ℂˣ).map (fun α : ℂˣ => 1 - (α : ℂ) * (β * x))).prod
  rw [Finset.prod_eq_multiset_prod, ← Fin.univ_val_map z, Multiset.map_map]
  rfl

section Spherical

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)} {r : ℕ}

private theorem spherical_heckePair_values
    (D : AutomorphicTwistSetup.{uF,uP} ψ r 0) (μ : HeckeCharacter F)
    (hμ : D.T'.isoClass = (RankOneHecke.cuspidal μ).isoClass)
    (v : FinitePlace F) (hv : D.SphericalAt v)
    (hvμ : v ∉ (RankOneHecke.presentation.{uF,uP} μ).exceptional)
    (χ : HeckeCharacter F) (hχ : χ.IsUnramifiedAt v) (z : ℂ) :
    let a : Multiset ℂˣ := D.P.spectralSystem.eigenvalues v hv.1
    let β := (μ.finiteUniformizerValue v : ℂ)
    let ξ := (χ.finiteUniformizerValue v : ℂ)
    let Xv := spectralPoint (residueCardinality v) z
    (D.localFactors χ (.inr v)).lFactor z = (eulerValue a (ξ * (β * Xv)))⁻¹ ∧
    (D.localFactors χ (.inr v)).dualLFactor z =
      (eulerValue (a.map Inv.inv) (ξ⁻¹ * (β⁻¹ * Xv)))⁻¹ := by
  dsimp only
  let R := RankOneHecke.presentation.{uF,uP} μ
  have hPresent : IsoClass.HasSpectralSystem.{uF,uP}
      (RankOneHecke.cuspidal μ).isoClass D.P'.spectralSystem :=
    ⟨D.T', D.P', hμ, rfl⟩
  have hSpec : D.P'.spectralSystem.eigenvalues v hv.2.1 =
      Eigenvalues.ofTuple (fun _ : Fin 1 => μ.finiteUniformizerValue v) := by
    rw [hPresent.eigenvalues_eq ⟨_, R, rfl, rfl⟩ v hv.2.1 hvμ]
    apply Eigenvalues.eulerPolynomial_injective
    exact (RankOneHecke.presentation_eulerPolynomial μ v hvμ).trans
      (by rw [Eigenvalues.eulerPolynomial_ofTuple, Fin.prod_univ_one])
  have hSpecd : D.Pd'.spectralSystem.eigenvalues v hv.2.2.2 =
      Eigenvalues.ofTuple (fun _ : Fin 1 => (μ.finiteUniformizerValue v)⁻¹) := by
    rw [eigenvalues_eq_map_inv_of_isContragredientOf D.T' D.Td' D.P' D.Pd' D.hTd'
      v hv.2.1 hv.2.2.2, hSpec]
    rfl
  have hDual := eigenvalues_eq_map_inv_of_isContragredientOf D.T D.Td D.P D.Pd D.hTd
    v hv.1 hv.2.2.1
  have hq := FinitePairFactorChoice.one_lt_residueCardinality v
  obtain ⟨c, hc, -⟩ := HighlyRamified.exists_spectralPoint_eq hq (χ.finiteUniformizerValue v).ne_zero
  have hcd : spectralPoint (residueCardinality v) (-c) = (χ.finiteUniformizerValue v : ℂ)⁻¹ := by
    rw [← hc]
    simp only [spectralPoint, neg_neg, Complex.cpow_neg, inv_inv]
  have hShift := spherical_factors_of_unramified_twist D v hv χ hχ c hc z
  have hOrd := (spherical_factors_one D v hv (c + z)).1
  have hDualOrd := (spherical_factors_one D v hv (-c + z)).2
  rw [hShift.1, hShift.2, hOrd, hDualOrd, hSpec, hSpecd, hDual,
    eval_pairEulerPolynomial_rankOne, eval_pairEulerPolynomial_rankOne]
  simp only [Sym.coe_map, Units.val_inv_eq_inv_val, spectralPoint_add hq, hc, hcd]
  constructor <;> congr 2 <;> rw [← mul_assoc, mul_comm]

end Spherical

private theorem spectralPoint_above
    {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (z : ℂ) :
    spectralPoint (residueCardinality w.1) z =
      spectralPoint (residueCardinality v) z ^ w.1.asIdeal.inertiaDeg (𝓞 F) := by
  unfold residueCardinality
  rw [RankinSelbergGlobal.EqualEulerPointwise.residueCardinality_canonical w.1,
    ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal,
    ← RankinSelbergGlobal.EqualEulerPointwise.residueCardinality_canonical v]
  simp only [spectralPoint, Nat.cast_pow, ← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul]

/-- The products of the ordinary and contragredient Euler factors of the norm-kernel twists
match those of the isobaric weak base change paired with the norm pullback of a Hecke character. -/
theorem isobaricWeakBaseChangeHeckePairMatching :
    IsobaricWeakBaseChangeHeckePairMatchingStatement.{uF,uE,uP,uQ,uI,uV,uW} := by
  intro F E _ _ _ _ _ _ _ _ _ I _ ψ ψE r m κ μ hκ A U hA hU hBC
  classical
  let μE : HeckeCharacter E := μ.comp (ideleClassNorm (K := F) (L := E))
  obtain ⟨S, hS⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt F μ
  have hSphA : ∀ᶠ v : FinitePlace F in cofinite, A.SphericalAt v := by
    filter_upwards [A.P.exceptional.eventually_cofinite_notMem,
      A.P'.exceptional.eventually_cofinite_notMem, A.Pd.exceptional.eventually_cofinite_notMem,
      A.Pd'.exceptional.eventually_cofinite_notMem] with v h h' hd hd'
    exact ⟨h, h', hd, hd'⟩
  have hSphU : ∀ᶠ v : FinitePlace F in cofinite, ∀ (i : I) (w : FinitePlacesAbove E v),
      (U i).SphericalAt w.1 := by
    refine Filter.eventually_all.mpr fun i => ?_
    filter_upwards [SpectralSystem.eventually_avoidsAbove (F := F) (U i).P.exceptional,
      SpectralSystem.eventually_avoidsAbove (F := F) (U i).P'.exceptional,
      SpectralSystem.eventually_avoidsAbove (F := F) (U i).Pd.exceptional,
      SpectralSystem.eventually_avoidsAbove (F := F) (U i).Pd'.exceptional] with v h h' hd hd'
    exact fun w => ⟨h w, h' w, hd w, hd' w⟩
  unfold CofiniteSphericalPairRankFamilyMatching
  filter_upwards [hSphA, hSphU, S.eventually_cofinite_notMem,
    (RankOneHecke.presentation.{uF,uP} μ).exceptional.eventually_cofinite_notMem,
    SpectralSystem.eventually_avoidsAbove (F := F) (RankOneHecke.presentation.{uE,uQ} μE).exceptional,
    actual_spectra_of_weakBaseChange A.P (fun i => (U i).P) hBC,
    HeckeCharacter.cyclicNormKernelUnramifiedOrder F E κ hκ]
    with v hv hUp hvS hvμ hwμ hSpec hκv
  obtain ⟨hvP, hwP, hPower⟩ := hSpec
  let ζ := κ.finiteUniformizerValue v
  let f := orderOf ζ
  have he (w : FinitePlacesAbove E v) : w.1.asIdeal.ramificationIdx (𝓞 F) = 1 := (hκv.2 w).1
  have hf_eq (w : FinitePlacesAbove E v) : w.1.asIdeal.inertiaDeg (𝓞 F) = f := (hκv.2 w).2.symm
  have hf : 0 < f := by
    obtain ⟨w⟩ : Nonempty (FinitePlacesAbove E v) := inferInstance
    rw [← hf_eq w]
    exact w.1.asIdeal.inertiaDeg_pos (𝓞 F)
  have hζ : IsPrimitiveRoot ζ f := IsPrimitiveRoot.orderOf ζ
  have hDegree : Module.finrank F E = Fintype.card (FinitePlacesAbove E v) * f := by
    simpa only [he, hf_eq, one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (finitePlacesAbove_sum_ramification_inertia (L := E) v).symm
  let a : Multiset ℂˣ := A.P.spectralSystem.eigenvalues v hv.1
  let b (w : FinitePlacesAbove E v) (i : I) : Multiset ℂˣ :=
    (U i).P.spectralSystem.eigenvalues w.1 (hUp i w).1
  have hb (w : FinitePlacesAbove E v) : (∑ i, b w i) = a.map (· ^ f) := by
    simpa only [hf_eq w] using hPower w
  have hbd (w : FinitePlacesAbove E v) :
      (∑ i, (b w i).map Inv.inv) = (a.map Inv.inv).map (· ^ f) := by
    calc
      _ = (∑ i, b w i).map Inv.inv :=
        (map_sum (Multiset.mapAddMonoidHom Inv.inv) (b w) Finset.univ).symm
      _ = _ := by simp only [hb w, Multiset.map_map, Function.comp_apply, inv_pow]
  have hκPow (j : ℕ) : (κ ^ j).IsUnramifiedAt v := by
    intro y hy
    change (κ ^ j) (finiteClassInclusion F v y) = 1
    rw [ContinuousMonoidHom.pow_apply]
    change (κ.finiteComponent v y) ^ j = 1
    rw [hκv.1 y hy, one_pow]
  have hκValue (j : ℕ) : ((κ ^ j).finiteUniformizerValue v : ℂ) = (ζ : ℂ) ^ j := by
    change ((κ ^ j)
      (finiteClassInclusion F v
        (CompletionPadic.padicField v).canonicalTopologicalData.uniformizerUnit) : ℂ) = _
    rw [ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    rfl
  have hNorm (w : FinitePlacesAbove E v) :
      (μE.finiteUniformizerValue w.1 : ℂ) = (μ.finiteUniformizerValue v : ℂ) ^ f := by
    change (HeckeCharacter.finiteUniformizerValue (μ.comp (ideleClassNorm (K := F) (L := E))) w.1 : ℂ) = _
    rw [Automorphic.Unramified.comp_ideleClassNorm_finiteUniformizerValue μ v w (he w) (hS v hvS),
      hf_eq w, Units.val_pow_eq_pow_val]
  refine ⟨fun _ => hv, hUp, he, fun z => ?_⟩
  let x := (μ.finiteUniformizerValue v : ℂ) * spectralPoint (residueCardinality v) z
  let xd := (μ.finiteUniformizerValue v : ℂ)⁻¹ * spectralPoint (residueCardinality v) z
  have hLower (j : Fin (Module.finrank F E)) :
      (A.localFactors (κ ^ (j : ℕ)) (.inr v)).lFactor z =
        (eulerValue a ((ζ : ℂ) ^ (j : ℕ) * x))⁻¹ ∧
      (A.localFactors (κ ^ (j : ℕ)) (.inr v)).dualLFactor z =
        (eulerValue (a.map Inv.inv) (((ζ⁻¹ : ℂˣ) : ℂ) ^ (j : ℕ) * xd))⁻¹ := by
    simpa only [hκValue, Units.val_inv_eq_inv_val, inv_pow] using
      spherical_heckePair_values A μ hA v hv hvμ (κ ^ (j : ℕ)) (hκPow j) z
  have hUpper (w : FinitePlacesAbove E v) (i : I) :
      ((U i).localFactors 1 (.inr w.1)).lFactor z = (eulerValue (b w i) (x ^ f))⁻¹ ∧
      ((U i).localFactors 1 (.inr w.1)).dualLFactor z =
        (eulerValue ((b w i).map Inv.inv) (xd ^ f))⁻¹ := by
    have hOne : (1 : HeckeCharacter E).IsUnramifiedAt w.1 := fun _ _ => rfl
    have hOneValue : ((1 : HeckeCharacter E).finiteUniformizerValue w.1 : ℂ) = 1 := rfl
    have hPoint := (spectralPoint_above v w z).trans (congrArg (fun n =>
      spectralPoint (residueCardinality v) z ^ n) (hf_eq w))
    simpa only [x, xd, hOneValue, inv_one, one_mul, hNorm w, hPoint, ← inv_pow, ← mul_pow] using
      spherical_heckePair_values (U i) μE (hU i) w.1 (hUp i w) (hwμ w) 1 hOne z
  let factors (i : I) := (U i).localFactors 1
  rw [(numberFieldProductFactors_finite factors v z).1,
    (numberFieldProductFactors_finite factors v z).2.1]
  constructor
  · simp only [hLower, hUpper, factors]
    exact eulerValue_matching hDegree hζ hf a b hb x
  · simp only [hLower, hUpper, factors]
    exact eulerValue_matching hDegree hζ.inv hf (a.map Inv.inv)
      (fun w i => (b w i).map Inv.inv) hbd xd

end Langlands.Global.CuspidalPairFunctionalEquation
