import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangePairMatchingStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof
import Langlands.Automorphic.ContragredientSphericalSpectrum
import Langlands.Automorphic.CuspidalTwistIdentities
import Langlands.Correspondence.CharacterSumConverse
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Mathlib.FieldTheory.KummerExtension

/-! # Euler matching of pairs under two isobaric weak base changes -/

noncomputable section

set_option autoImplicit false

universe uF uE uP uQ uV uW uA uB uC uD

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Filter Polynomial
open Langlands.Automorphic Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.Global.AdelicFunctoriality Langlands.Global.FunctionalEquationComparison
open Langlands.RankinSelberg Langlands.Unramified
open scoped NumberField

section Spectra

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

private theorem indexedSpectra_of_attachment {I : Type*} [Fintype I] {r : I → ℕ}
    (a : ∀ i, IsoClass F (r i))
    {s : SpectralSystem (FinitePlace F)
      (IsobaricData.rank (Finset.univ.val.map fun i => PositiveRankCuspidalClass.ofFixedRank (a i)))}
    (hs : IsobaricData.HasSpectralSystem.{uF,uV}
      (Finset.univ.val.map fun i => PositiveRankCuspidalClass.ofFixedRank (a i)) s) :
    ∃ (b : ∀ i, SpectralSystem (FinitePlace F) (r i + 1)),
      (∀ i, (a i).HasSpectralSystem.{uF,uV} (b i)) ∧
        (SpectralSystem.finiteSum b).SameEulerPolynomials s := by
  classical
  obtain ⟨k, σ, hσ, t, ht, hts⟩ := hs
  obtain ⟨e, he⟩ := LocalFactor.exists_equiv_of_map_univ_eq hσ.symm
  have transport (c d : PositiveRankCuspidalClass F) (h : c = d)
      (t₀ : SpectralSystem (FinitePlace F) c.rank)
      (ht₀ : c.HasSpectralSystem.{uF,uV} t₀) :
      ∃ (b₀ : SpectralSystem (FinitePlace F) d.rank),
        d.HasSpectralSystem.{uF,uV} b₀ ∧
        ∀ v (hb : v ∉ b₀.exceptional) (ht : v ∉ t₀.exceptional),
          b₀.eulerPolynomial v hb = t₀.eulerPolynomial v ht := by
    subst d
    exact ⟨t₀, ht₀, fun _ _ _ => rfl⟩
  choose b hb hbt using fun i => transport _ _ (he i) (t (e i)) (ht (e i))
  have hSum : (SpectralSystem.finiteSum b).SameEulerPolynomials (SpectralSystem.finiteSum t) := by
    refine Eventually.of_forall fun v hv hv' => ?_
    rw [SpectralSystem.finiteSum_eulerPolynomial b v hv,
      SpectralSystem.finiteSum_eulerPolynomial t v hv']
    calc
      _ = ∏ i, (t (e i)).eulerPolynomial v (SpectralSystem.not_mem_exceptional t v hv' (e i)) :=
        Finset.prod_congr rfl fun i _ => hbt i v _ _
      _ = _ := e.prod_comp fun j => (t j).eulerPolynomial v
        (SpectralSystem.not_mem_exceptional t v hv' j)
  exact ⟨b, hb, hSum.trans hts⟩

private theorem rank_of_indexed_classes {I : Type*} [Fintype I] {r : I → ℕ}
    (a : ∀ i, IsoClass F (r i)) :
    (∑ i, (r i + 1)) =
      IsobaricData.rank (Finset.univ.val.map fun i => PositiveRankCuspidalClass.ofFixedRank (a i)) := by
  rw [IsobaricData.rank_eq_sum, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

omit [NumberField F] [CompactSpace (AdeleQuotient F)] in
private theorem finiteSum_spectra_of_weakBaseChange
    {E : Type uE} [Field E] [NumberField E] [Algebra F E]
    {I J : Type*} [Fintype I] [Fintype J] {r : I → ℕ} {m : J → ℕ}
    (s : ∀ i, SpectralSystem (FinitePlace F) (r i))
    (t : ∀ j, SpectralSystem (FinitePlace E) (m j))
    {n₀ m₀ : ℕ} {s₀ : SpectralSystem (FinitePlace F) n₀} {t₀ : SpectralSystem (FinitePlace E) m₀}
    (h₀ : m₀ = n₀)
    (hBC : SpectralSystem.IsArithmeticWeakBaseChangeOf (h₀ ▸ t₀) s₀)
    (hRankLower : (∑ i, r i) = n₀) (hRankUpper : (∑ j, m j) = m₀)
    (hLower : (SpectralSystem.finiteSum s).SameEulerPolynomials s₀)
    (hUpper : (SpectralSystem.finiteSum t).SameEulerPolynomials t₀) :
    ∀ᶠ v : FinitePlace F in cofinite,
      ∃ (hv : ∀ i, v ∉ (s i).exceptional)
        (hw : ∀ (w : FinitePlacesAbove E v) (j : J), w.1 ∉ (t j).exceptional),
        ∀ w : FinitePlacesAbove E v,
          (∑ j, ((t j).eigenvalues w.1 (hw w j) : Multiset ℂˣ)) =
            (∑ i, ((s i).eigenvalues v (hv i) : Multiset ℂˣ)).map
              (· ^ w.1.asIdeal.inertiaDeg (𝓞 F)) := by
  subst m₀
  let lower : SpectralSystem (FinitePlace F) n₀ := hRankLower ▸ SpectralSystem.finiteSum s
  let upper : SpectralSystem (FinitePlace E) n₀ := hRankUpper ▸ SpectralSystem.finiteSum t
  have hCastLower : s₀.SameEulerPolynomials lower :=
    hLower.symm.trans (SpectralSystem.sameEulerPolynomials_eqRec hRankLower
      (SpectralSystem.finiteSum s))
  have hCastUpper : t₀.SameEulerPolynomials upper :=
    hUpper.symm.trans (SpectralSystem.sameEulerPolynomials_eqRec hRankUpper
      (SpectralSystem.finiteSum t))
  have hBC' : upper.IsArithmeticWeakBaseChangeOf lower :=
    hBC.of_sameEulerPolynomials hCastLower hCastUpper
  filter_upwards [hBC'] with v hv
  obtain ⟨hv, hw, -, hPower⟩ := hv
  have hv' : v ∉ (SpectralSystem.finiteSum s).exceptional := by
    simpa only [lower, SpectralSystem.exceptional_eqRec] using hv
  have hw' (w : FinitePlacesAbove E v) : w.1 ∉ SpectralSystem.familyExceptional t := by
    change w.1 ∉ (SpectralSystem.finiteSum t).exceptional
    simpa only [upper, SpectralSystem.exceptional_eqRec] using hw w
  refine ⟨SpectralSystem.not_mem_exceptional s v hv',
    fun w => SpectralSystem.not_mem_exceptional t w.1 (hw' w), fun w => ?_⟩
  calc
    _ = ((SpectralSystem.finiteSum t).eigenvalues w.1 (hw' w) : Multiset ℂˣ) := rfl
    _ = (upper.eigenvalues w.1 (hw w) : Multiset ℂˣ) :=
      (SpectralSystem.coe_eigenvalues_eqRec hRankUpper (SpectralSystem.finiteSum t) w.1 (hw w) (hw' w)).symm
    _ = (lower.eigenvalues v hv : Multiset ℂˣ).map (· ^ w.1.asIdeal.inertiaDeg (𝓞 F)) :=
      congrArg (fun b : Eigenvalues n₀ => (b : Multiset ℂˣ)) (hPower w)
    _ = _ := congrArg (Multiset.map (· ^ w.1.asIdeal.inertiaDeg (𝓞 F)))
      (SpectralSystem.coe_eigenvalues_eqRec hRankLower (SpectralSystem.finiteSum s) v hv hv')

set_option maxHeartbeats 1000000 in
private theorem indexedSpectra_of_weakBaseChange
    {E : Type uE} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)]
    {I J : Type*} [Fintype I] [Fintype J] {r : I → ℕ} {m : J → ℕ}
    (a : ∀ i, IsoClass F (r i)) (c : ∀ j, IsoClass E (m j))
    (hBC : IsobaricData.IsWeakBaseChangeOf.{uF,uE,uV,uW}
      (Finset.univ.val.map fun j => PositiveRankCuspidalClass.ofFixedRank (c j))
      (Finset.univ.val.map fun i => PositiveRankCuspidalClass.ofFixedRank (a i))) :
    ∃ (s : ∀ i, SpectralSystem (FinitePlace F) (r i + 1))
      (t : ∀ j, SpectralSystem (FinitePlace E) (m j + 1)),
      (∀ i, (a i).HasSpectralSystem.{uF,uV} (s i)) ∧
      (∀ j, (c j).HasSpectralSystem.{uE,uW} (t j)) ∧
      ∀ᶠ v : FinitePlace F in cofinite,
        ∃ (hv : ∀ i, v ∉ (s i).exceptional)
          (hw : ∀ (w : FinitePlacesAbove E v) (j : J), w.1 ∉ (t j).exceptional),
          ∀ w : FinitePlacesAbove E v,
            (∑ j, ((t j).eigenvalues w.1 (hw w j) : Multiset ℂˣ)) =
              (∑ i, ((s i).eigenvalues v (hv i) : Multiset ℂˣ)).map
                (· ^ w.1.asIdeal.inertiaDeg (𝓞 F)) := by
  obtain ⟨h, s₀, t₀, hs₀, ht₀, hpow⟩ := hBC
  obtain ⟨s, hs, hLower⟩ := indexedSpectra_of_attachment a hs₀
  obtain ⟨t, ht, hUpper⟩ := indexedSpectra_of_attachment c ht₀
  exact ⟨s, t, hs, ht, finiteSum_spectra_of_weakBaseChange s t h hpow
    (rank_of_indexed_classes a) (rank_of_indexed_classes c) hLower hUpper⟩

end Spectra

section FiniteProducts

private def tensorSpectrum (a b : Multiset ℂˣ) : Multiset ℂˣ :=
  (a ×ˢ b).map fun p => p.1 * p.2

private theorem tensorSpectrum_map (φ : ℂˣ →* ℂˣ) (a b : Multiset ℂˣ) :
    tensorSpectrum (a.map φ) (b.map φ) = (tensorSpectrum a b).map φ := by
  simp only [tensorSpectrum, SProd.sprod, Multiset.product, Multiset.map_bind,
    Multiset.bind_map, Multiset.map_map, Function.comp_apply, map_mul]

private theorem sum_tensorSpectrum {I J : Type*} [Fintype I] [Fintype J]
    (a : I → Multiset ℂˣ) (b : J → Multiset ℂˣ) :
    (∑ p : I × J, tensorSpectrum (a p.1) (b p.2)) =
      tensorSpectrum (∑ i, a i) (∑ j, b j) := by
  let left (y : Multiset ℂˣ) : Multiset ℂˣ →+ Multiset ℂˣ :=
    { toFun := fun x => tensorSpectrum x y
      map_zero' := by simp [tensorSpectrum]
      map_add' := fun x x' => by simp [tensorSpectrum] }
  let right (x : Multiset ℂˣ) : Multiset ℂˣ →+ Multiset ℂˣ :=
    { toFun := fun y => tensorSpectrum x y
      map_zero' := by simp [tensorSpectrum]
      map_add' := fun y y' => by simp [tensorSpectrum] }
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, tensorSpectrum (a i) (∑ j, b j) :=
      Finset.sum_congr rfl fun i _ => (map_sum (right (a i)) b Finset.univ).symm
    _ = _ := (map_sum (left (∑ j, b j)) a Finset.univ).symm

private def eulerValue (a : Multiset ℂˣ) (x : ℂ) : ℂ :=
  (a.map fun α : ℂˣ => 1 - (α : ℂ) * x).prod

private theorem eval_pairEulerPolynomial {n m : ℕ} (a : Eigenvalues n) (b : Eigenvalues m) (x : ℂ) :
    (pairEulerPolynomial a b).eval x = eulerValue (tensorSpectrum a b) x := by
  simp only [pairEulerPolynomial, eulerValue, tensorSpectrum, eval_multiset_prod, Multiset.map_map,
    Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X, Units.val_mul]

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

private theorem prod_inv_eulerValue {I : Type*} [Fintype I] (a : I → Multiset ℂˣ) (x : ℂ) :
    (∏ i, (eulerValue (a i) x)⁻¹) = (eulerValue (∑ i, a i) x)⁻¹ := by
  rw [Finset.prod_inv_distrib]
  let φ := Multiset.mapAddMonoidHom (fun α : ℂˣ => 1 - (α : ℂ) * x)
  change (∏ i, (φ (a i)).prod)⁻¹ = (φ (∑ i, a i)).prod⁻¹
  rw [map_sum, Multiset.prod_sum]

set_option maxHeartbeats 1000000 in
private theorem eulerValue_matching {I J W : Type*} [Fintype I] [Fintype J] [Fintype W]
    {n f : ℕ} (hn : n = Fintype.card W * f) {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ f)
    (hf : 0 < f) (a : I → Multiset ℂˣ) (b : W → J → Multiset ℂˣ)
    (hb : ∀ w, (∑ j, b w j) = (∑ i, a i).map (· ^ f)) (x : ℂ) :
    (∏ p : I × Fin n, (eulerValue (a p.1) ((ζ : ℂ) ^ (p.2 : ℕ) * x))⁻¹) =
      ∏ w, ∏ j, (eulerValue (b w j) (x ^ f))⁻¹ := by
  subst n
  let y (j : Fin (Fintype.card W * f)) : ℂ := (ζ : ℂ) ^ (j : ℕ) * x
  change (∏ p : I × Fin (Fintype.card W * f), (eulerValue (a p.1) (y p.2))⁻¹) = _
  calc
    _ = ∏ j, ∏ i, (eulerValue (a i) (y j))⁻¹ := by
      rw [Fintype.prod_prod_type]
      exact Finset.prod_comm
    _ = ∏ j, (eulerValue (∑ i, a i) (y j))⁻¹ :=
      Finset.prod_congr rfl fun j _ => prod_inv_eulerValue a (y j)
    _ = (∏ j, eulerValue (∑ i, a i) (y j))⁻¹ :=
      Finset.prod_inv_distrib _
    _ = _ := by
      rw [show (∏ j, eulerValue (∑ i, a i) (y j)) =
        eulerValue ((∑ i, a i).map (· ^ f)) (x ^ f) ^ Fintype.card W
        from prod_eulerValue hζ hf (Fintype.card W) _ x]
      have hw (w : W) : (∏ j, (eulerValue (b w j) (x ^ f))⁻¹) =
          (eulerValue ((∑ i, a i).map (· ^ f)) (x ^ f))⁻¹ := by
        rw [prod_inv_eulerValue, hb w]
      simp only [hw, Finset.prod_const, Finset.card_univ, inv_pow]

end FiniteProducts

section Spherical

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)} {r t : ℕ}

private def pairExceptional (P : AutomorphicTwistSetup.{uF,uP} ψ r t) : Finset (FinitePlace F) := by
  classical
  exact P.P.exceptional ∪ P.P'.exceptional ∪ P.Pd.exceptional ∪ P.Pd'.exceptional

private theorem sphericalAt_iff (P : AutomorphicTwistSetup.{uF,uP} ψ r t) (v : FinitePlace F) :
    P.SphericalAt v ↔ v ∉ pairExceptional P := by
  simp only [AutomorphicTwistSetup.SphericalAt, pairExceptional, Finset.mem_union, not_or, and_assoc]

private theorem spherical_pair_values
    (P : AutomorphicTwistSetup.{uF,uP} ψ r t) (v : FinitePlace F) (hv : P.SphericalAt v)
    {a : Eigenvalues (r + 1)} {b : Eigenvalues (t + 1)}
    (ha : P.P.spectralSystem.eigenvalues v hv.1 = a)
    (hb : P.P'.spectralSystem.eigenvalues v hv.2.1 = b)
    (χ : HeckeCharacter F) (hχ : χ.IsUnramifiedAt v) (z : ℂ) :
    let T := tensorSpectrum a b
    let ξ := (χ.finiteUniformizerValue v : ℂ)
    let Xv := spectralPoint (residueCardinality v) z
    (P.localFactors χ (.inr v)).lFactor z = (eulerValue T (ξ * Xv))⁻¹ ∧
    (P.localFactors χ (.inr v)).dualLFactor z = (eulerValue (T.map Inv.inv) (ξ⁻¹ * Xv))⁻¹ := by
  dsimp only
  have hq := FinitePairFactorChoice.one_lt_residueCardinality v
  obtain ⟨c, hc, -⟩ := HighlyRamified.exists_spectralPoint_eq hq (χ.finiteUniformizerValue v).ne_zero
  have hcd : spectralPoint (residueCardinality v) (-c) = (χ.finiteUniformizerValue v : ℂ)⁻¹ := by
    rw [← hc]
    simp only [spectralPoint, neg_neg, Complex.cpow_neg, inv_inv]
  have hShift := spherical_factors_of_unramified_twist P v hv χ hχ c hc z
  have hOrd := (spherical_factors_one P v hv (c + z)).1
  have hDual := (spherical_factors_one P v hv (-c + z)).2
  have had := eigenvalues_eq_map_inv_of_isContragredientOf P.T P.Td P.P P.Pd P.hTd
    v hv.1 hv.2.2.1
  have hbd := eigenvalues_eq_map_inv_of_isContragredientOf P.T' P.Td' P.P' P.Pd' P.hTd'
    v hv.2.1 hv.2.2.2
  rw [hShift.1, hShift.2, hOrd, hDual, had, hbd, ha, hb,
    eval_pairEulerPolynomial, eval_pairEulerPolynomial]
  have hInvTensor := tensorSpectrum_map (invMonoidHom (α := ℂˣ))
    (a : Multiset ℂˣ) (b : Multiset ℂˣ)
  simp only [coe_invMonoidHom] at hInvTensor
  simp only [Sym.coe_map, spectralPoint_add hq, hc, hcd, hInvTensor]
  constructor <;> congr 2 <;> exact mul_comm _ _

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

set_option maxHeartbeats 1000000 in
/-- The products of the ordinary and contragredient Euler factors of the norm-kernel twists
match those of two isobaric weak base changes at a cofinite set of spherical places. -/
theorem isobaricWeakBaseChangePairMatching :
    IsobaricWeakBaseChangePairMatchingStatement.{uF,uE,uP,uQ,uV,uW,uA,uB,uC,uD} := by
  intro F E _ _ _ _ _ _ _ _ _ A _ B _ C _ D _ ψ ψE r t m n κ hκ a b c d P Q hP hQ hAC hBD
  classical
  obtain ⟨aS, cS, ha, hc, hPowerA⟩ := indexedSpectra_of_weakBaseChange a c hAC
  obtain ⟨bS, dS, hb, hd, hPowerB⟩ := indexedSpectra_of_weakBaseChange b d hBD
  have hSphP : ∀ᶠ v : FinitePlace F in cofinite, ∀ p : A × B, (P p).SphericalAt v :=
    Filter.eventually_all.mpr fun p => (pairExceptional (P p)).eventually_cofinite_notMem.mono
      fun v hv => (sphericalAt_iff (P p) v).mpr hv
  have hSphQ : ∀ᶠ v : FinitePlace F in cofinite, ∀ (q : C × D) (w : FinitePlacesAbove E v),
      (Q q).SphericalAt w.1 :=
    Filter.eventually_all.mpr fun q =>
      (SpectralSystem.eventually_avoidsAbove (F := F) (pairExceptional (Q q))).mono
        fun _ hv w => (sphericalAt_iff (Q q) w.1).mpr (hv w)
  unfold CofiniteSphericalPairRankFamilyMatching
  filter_upwards [hSphP, hSphQ, hPowerA, hPowerB,
    HeckeCharacter.cyclicNormKernelUnramifiedOrder F E κ hκ] with v hvP hwQ hA hB hκv
  obtain ⟨hvA, hwC, hA⟩ := hA
  obtain ⟨hvB, hwD, hB⟩ := hB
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
  let aVal (i : A) : Multiset ℂˣ := (aS i).eigenvalues v (hvA i)
  let bVal (j : B) : Multiset ℂˣ := (bS j).eigenvalues v (hvB j)
  let cVal (w : FinitePlacesAbove E v) (k : C) : Multiset ℂˣ := (cS k).eigenvalues w.1 (hwC w k)
  let dVal (w : FinitePlacesAbove E v) (l : D) : Multiset ℂˣ := (dS l).eigenvalues w.1 (hwD w l)
  let lower (p : A × B) : Multiset ℂˣ := tensorSpectrum (aVal p.1) (bVal p.2)
  let upper (w : FinitePlacesAbove E v) (q : C × D) : Multiset ℂˣ :=
    tensorSpectrum (cVal w q.1) (dVal w q.2)
  have hTensor (w : FinitePlacesAbove E v) : (∑ q, upper w q) = (∑ p, lower p).map (· ^ f) := by
    unfold upper lower
    have hAC' : (∑ k, cVal w k) = (∑ i, aVal i).map (· ^ f) := by
      simpa only [hf_eq w] using hA w
    have hBD' : (∑ l, dVal w l) = (∑ j, bVal j).map (· ^ f) := by
      simpa only [hf_eq w] using hB w
    rw [sum_tensorSpectrum (cVal w) (dVal w), sum_tensorSpectrum aVal bVal, hAC', hBD']
    exact tensorSpectrum_map (powMonoidHom f) _ _
  have hTensorDual (w : FinitePlacesAbove E v) :
      (∑ q, (upper w q).map Inv.inv) = (∑ p, (lower p).map Inv.inv).map (· ^ f) := by
    calc
      _ = (∑ q, upper w q).map Inv.inv :=
        (map_sum (Multiset.mapAddMonoidHom Inv.inv) (upper w) Finset.univ).symm
      _ = ((∑ p, lower p).map Inv.inv).map (· ^ f) := by
        simp only [hTensor w, Multiset.map_map, Function.comp_apply, inv_pow]
      _ = _ := congrArg (Multiset.map (· ^ f))
        (map_sum (Multiset.mapAddMonoidHom Inv.inv) lower Finset.univ)
  have hκPow (j : ℕ) : (κ ^ j).IsUnramifiedAt v := by
    intro y hy
    change (κ ^ j) (finiteClassInclusion F v y) = 1
    rw [ContinuousMonoidHom.pow_apply]
    change (κ.finiteComponent v y) ^ j = 1
    rw [hκv.1 y hy, one_pow]
  have hκValue (j : ℕ) : ((κ ^ j).finiteUniformizerValue v : ℂ) = (ζ : ℂ) ^ j := by
    rw [Harris.DescentPairPole.finiteUniformizerValue_pow, Units.val_pow_eq_pow_val]
  refine ⟨fun p => hvP p.1, hwQ, he, fun z => ?_⟩
  let x := spectralPoint (residueCardinality v) z
  have hLower (p : A × B) (j : Fin (Module.finrank F E)) :
      ((P p).localFactors (κ ^ (j : ℕ)) (.inr v)).lFactor z =
        (eulerValue (lower p) ((ζ : ℂ) ^ (j : ℕ) * x))⁻¹ ∧
      ((P p).localFactors (κ ^ (j : ℕ)) (.inr v)).dualLFactor z =
        (eulerValue ((lower p).map Inv.inv) (((ζ⁻¹ : ℂˣ) : ℂ) ^ (j : ℕ) * x))⁻¹ := by
    have ha' := (ha p.1).eigenvalues_eq ⟨(P p).T, (P p).P, (hP p).1, rfl⟩ v
      (hvA p.1) (hvP p).1
    have hb' := (hb p.2).eigenvalues_eq ⟨(P p).T', (P p).P', (hP p).2, rfl⟩ v
      (hvB p.2) (hvP p).2.1
    simpa only [lower, aVal, bVal, x, hκValue, Units.val_inv_eq_inv_val, inv_pow] using
      spherical_pair_values (P p) v (hvP p) ha'.symm hb'.symm _ (hκPow j) z
  have hUpper (w : FinitePlacesAbove E v) (q : C × D) :
      ((Q q).localFactors 1 (.inr w.1)).lFactor z = (eulerValue (upper w q) (x ^ f))⁻¹ ∧
      ((Q q).localFactors 1 (.inr w.1)).dualLFactor z =
        (eulerValue ((upper w q).map Inv.inv) (x ^ f))⁻¹ := by
    have hc' := (hc q.1).eigenvalues_eq ⟨(Q q).T, (Q q).P, (hQ q).1, rfl⟩ w.1
      (hwC w q.1) (hwQ q w).1
    have hd' := (hd q.2).eigenvalues_eq ⟨(Q q).T', (Q q).P', (hQ q).2, rfl⟩ w.1
      (hwD w q.2) (hwQ q w).2.1
    have hOne : (1 : HeckeCharacter E).IsUnramifiedAt w.1 := fun _ _ => rfl
    have hOneValue : ((1 : HeckeCharacter E).finiteUniformizerValue w.1 : ℂ) = 1 := rfl
    have hPoint : spectralPoint (residueCardinality w.1) z = x ^ f := by
      rw [spectralPoint_above v w z, hf_eq w]
    simpa only [upper, cVal, dVal, hOneValue, inv_one, one_mul, hPoint] using
      spherical_pair_values (Q q) w.1 (hwQ q w) hc'.symm hd'.symm 1 hOne z
  let factors (q : C × D) := (Q q).localFactors 1
  rw [(numberFieldProductFactors_finite factors v z).1,
    (numberFieldProductFactors_finite factors v z).2.1]
  constructor
  · simp only [hLower, hUpper, factors]
    exact eulerValue_matching hDegree hζ hf lower upper hTensor x
  · simp only [hLower, hUpper, factors]
    exact eulerValue_matching hDegree hζ.inv hf (fun p => (lower p).map Inv.inv)
      (fun w q => (upper w q).map Inv.inv) hTensorDual x

end Langlands.Global.CuspidalPairFunctionalEquation
