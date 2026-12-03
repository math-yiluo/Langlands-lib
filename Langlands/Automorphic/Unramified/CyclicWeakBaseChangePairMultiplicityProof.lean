import Langlands.Automorphic.Unramified.CyclicWeakBaseChangePairMultiplicityUniverseZeroStatement
import Langlands.Automorphic.Unramified.CyclicPrimeSingletonBaseChange
import Langlands.Automorphic.Unramified.CyclicCuspidalLocalProduct
import Langlands.Automorphic.Unramified.IsobaricArithmeticSpectralTransport
import Langlands.Automorphic.ContragredientSphericalSpectrum
import Langlands.Automorphic.ContragredientSymmetry
import Langlands.Automorphic.ContragredientUniqueness
import Langlands.Automorphic.CuspidalDualPresentationExistenceProof
import Langlands.Automorphic.CuspidalSpectralDeterminantTwist
import Langlands.Automorphic.CuspidalUnitaryContragredientExistenceProof
import Langlands.Automorphic.OperatorDeterminantUnitary
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.Global.Factors.CuspidalPairAbsoluteConvergence
import Langlands.Global.Factors.CuspidalPairBoundaryNonvanishingUniverseZeroProof
import Langlands.Global.Factors.CuspidalPartialPairOrderOneProof
import Langlands.Global.Factors.WeakInductionPairLogLimitProof
import Mathlib.Algebra.BigOperators.WithTop

/-! # Constituent-pair multiplicities under cyclic weak base change -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators NumberField

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Filter Polynomial
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open CuspidalPairBoundaryNonvanishing CuspidalPairFunctionalEquation
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

/-- The pair denominator evaluated at `x`, expressed in the underlying multisets. -/
private def pairDenominator (a b : Multiset ℂˣ) (x : ℂ) : ℂ :=
  (a.map fun α : ℂˣ => (b.map fun β : ℂˣ => 1 - (α : ℂ) * (β : ℂ) * x).prod).prod

private theorem pairEulerPolynomial_eval {n m : ℕ} (a : Eigenvalues n) (b : Eigenvalues m)
    (x : ℂ) : (pairEulerPolynomial a b).eval x = pairDenominator a b x := by
  simp only [pairEulerPolynomial, eval_multiset_prod, Multiset.map_map, Function.comp_apply,
    eval_sub, eval_one, eval_mul, eval_C, eval_X, Multiset.prod_map_product_eq_prod_prod,
    pairDenominator]

private theorem multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (a : ι → Multiset α)
    (f : α → β) : (∑ i ∈ s, a i).map f = ∑ i ∈ s, (a i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ s

private theorem pairDenominator_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → Multiset ℂˣ) (b : κ → Multiset ℂˣ) (x : ℂ) :
    pairDenominator (∑ i, a i) (∑ j, b j) x = ∏ i, ∏ j, pairDenominator (a i) (b j) x := by
  simp only [pairDenominator, multiset_map_finset_sum, Multiset.prod_sum, Multiset.prod_map_prod]

/-- Cyclotomic comparison for two aggregate spectra, using inverse eigenvalues
in the second variable. -/
private theorem pairDenominator_twisted_prod (d g f : ℕ) (hdegree : d = g * f)
    (ζ : ℂˣ) (hζ : orderOf ζ = f) (hf : 0 < f) (a b : Multiset ℂˣ) (x : ℂ) :
    (∏ i : Fin d, pairDenominator (a.map fun α => ζ ^ (i : ℕ) * α) (b.map Inv.inv) x) =
      pairDenominator (a.map fun α => α ^ f) (b.map fun β => (β ^ f)⁻¹) (x ^ f) ^ g := by
  let A : Eigenvalues a.card := ⟨a, rfl⟩
  let B : Eigenvalues b.card := ⟨b.map Inv.inv, Multiset.card_map _ _⟩
  have hfd : f ∣ d := ⟨g, hdegree.trans (Nat.mul_comm g f)⟩
  have hdiv : d / f = g := by rw [hdegree, Nat.mul_div_cancel _ hf]
  have h := cyclicCuspidalLocalProduct A B ζ x hf (IsPrimitiveRoot.iff_orderOf.mpr hζ) hfd
  simp only [pairEulerPolynomial_eval, hdiv] at h
  change (∏ i : Fin d, pairDenominator (a.map fun α => ζ ^ (i : ℕ) * α) (b.map Inv.inv) x) =
    pairDenominator (a.map fun α => α ^ f) ((b.map Inv.inv).map fun β => β ^ f) (x ^ f) ^ g at h
  simpa only [Multiset.map_map, Function.comp_apply, inv_pow] using h

private theorem multiset_eq_of_eulerPolynomial {n m : ℕ} (a : Eigenvalues n) (b : Eigenvalues m)
    (h : a.eulerPolynomial = b.eulerPolynomial) : (a : Multiset ℂˣ) = (b : Multiset ℂˣ) := by
  have hrank : n = m := by simpa using congrArg Polynomial.natDegree h
  subst m
  exact congrArg Subtype.val (Eigenvalues.eulerPolynomial_injective h)

/-- The underlying multiset of the supplied finite sum of spectra. -/
private def sumSpectra {I ι : Type*} [Fintype ι] {r : ι → ℕ}
    (A : ∀ i, SpectralSystem I (r i)) (v : I) (hv : v ∉ SpectralSystem.familyExceptional A) :
    Multiset ℂˣ :=
  (SpectralSystem.finiteSum A).eigenvalues v hv

private theorem sumSpectra_eq_sum {I ι : Type*} [Fintype ι] {r : ι → ℕ}
    (A : ∀ i, SpectralSystem I (r i)) (v : I) (hv : v ∉ SpectralSystem.familyExceptional A) :
    sumSpectra A v hv =
      ∑ i, ((A i).eigenvalues v (SpectralSystem.not_mem_exceptional A v hv i) : Multiset ℂˣ) :=
  rfl

section AttachedSpectra

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E]

omit [NumberField F] in
private theorem eventually_all_above {P : FinitePlace E → Prop}
    (h : ∀ᶠ u in cofinite, P u) :
    ∀ᶠ v : FinitePlace F in cofinite, ∀ w : FinitePlacesAbove E v, P w.1 := by
  classical
  have hbad := eventually_cofinite.mp h
  filter_upwards [SpectralSystem.eventually_avoidsAbove (F := F) hbad.toFinset] with v hv w
  by_contra hn
  exact hv w (hbad.mem_toFinset.mpr hn)

omit [NumberField F] in
set_option maxHeartbeats 800000 in
/-- Weak base change at every place above a cofinite set compares the attached
aggregate multisets, with the original constituent multiplicities. -/
private theorem eventually_attachedPower {ι κ : Type} [Fintype ι] [Fintype κ]
    {r : ι → ℕ} {t : κ → ℕ} {n m : ℕ}
    (A : ∀ i, SpectralSystem (FinitePlace F) (r i))
    (B : ∀ j, SpectralSystem (FinitePlace E) (t j))
    {s : SpectralSystem (FinitePlace F) n} {z : SpectralSystem (FinitePlace E) m} (hr : m = n)
    (hA : (SpectralSystem.finiteSum A).SameEulerPolynomials s)
    (hB : (SpectralSystem.finiteSum B).SameEulerPolynomials z)
    (hbc : (hr ▸ z : SpectralSystem (FinitePlace E) n).IsArithmeticWeakBaseChangeOf s) :
    ∀ᶠ v : FinitePlace F in cofinite,
      ∃ (hv : v ∉ SpectralSystem.familyExceptional A)
        (hw : ∀ w : FinitePlacesAbove E v, w.1 ∉ SpectralSystem.familyExceptional B),
      ∀ w : FinitePlacesAbove E v,
        sumSpectra B w.1 (hw w) =
          (sumSpectra A v hv).map (fun α => α ^ w.1.asIdeal.inertiaDeg (𝓞 F)) := by
  subst n
  filter_upwards [hbc, hA, eventually_all_above (F := F) hB,
    (SpectralSystem.familyExceptional A).eventually_cofinite_notMem,
    SpectralSystem.eventually_avoidsAbove (F := F) (SpectralSystem.familyExceptional B)]
    with v hbc' hAv hBv hv hw
  obtain ⟨hs, hz, _, hpow⟩ := hbc'
  refine ⟨hv, hw, fun w => ?_⟩
  have hleft := multiset_eq_of_eulerPolynomial
    ((SpectralSystem.finiteSum A).eigenvalues v hv) (s.eigenvalues v hs) (hAv hv hs)
  have hright := multiset_eq_of_eulerPolynomial
    ((SpectralSystem.finiteSum B).eigenvalues w.1 (hw w)) (z.eigenvalues w.1 (hz w))
    (hBv w (hw w) (hz w))
  change ((SpectralSystem.finiteSum B).eigenvalues w.1 (hw w) : Multiset ℂˣ) =
    (((SpectralSystem.finiteSum A).eigenvalues v hv : Multiset ℂˣ).map
      fun α => α ^ w.1.asIdeal.inertiaDeg (𝓞 F))
  rw [hright, hleft, hpow w]
  rfl

end AttachedSpectra

section Places

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E]

private theorem spectralPoint_above (v : FinitePlace F) (w : FinitePlacesAbove E v) (s : ℂ) :
    RankinSelberg.spectralPoint (residueCardinality w.1) s =
      RankinSelberg.spectralPoint (residueCardinality v) s ^ w.1.asIdeal.inertiaDeg (𝓞 F) := by
  have hq : residueCardinality w.1 =
      residueCardinality v ^ w.1.asIdeal.inertiaDeg (𝓞 F) :=
    WeakInductionPairLog.residueCard_above v w
  rw [hq]
  simp only [RankinSelberg.spectralPoint, Nat.cast_pow, ← Complex.cpow_nat_mul,
    Complex.natCast_cpow_natCast_mul]

/-- The local factors over the places above `v` reproduce the complete product
over the powers of the norm-kernel character at `v`. -/
private theorem pairDenominator_places (v : FinitePlace F) (ζ : ℂˣ)
    (hζ : ∀ w : FinitePlacesAbove E v, w.1.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
      orderOf ζ = w.1.asIdeal.inertiaDeg (𝓞 F))
    (a b : Multiset ℂˣ) (s : ℂ) :
    (∏ i : Fin (Module.finrank F E), pairDenominator (a.map fun α => ζ ^ (i : ℕ) * α)
      (b.map Inv.inv) (RankinSelberg.spectralPoint (residueCardinality v) s)) =
    ∏ w : FinitePlacesAbove E v,
      pairDenominator (a.map fun α => α ^ w.1.asIdeal.inertiaDeg (𝓞 F))
        (b.map fun β => (β ^ w.1.asIdeal.inertiaDeg (𝓞 F))⁻¹)
        (RankinSelberg.spectralPoint (residueCardinality w.1) s) := by
  let f := orderOf ζ
  let g := Fintype.card (FinitePlacesAbove E v)
  let x := RankinSelberg.spectralPoint (residueCardinality v) s
  have hlocalDegree (w : FinitePlacesAbove E v) :
      w.1.asIdeal.ramificationIdx (𝓞 F) * w.1.asIdeal.inertiaDeg (𝓞 F) = f := by
    rw [(hζ w).1, one_mul, ← (hζ w).2]
  have hdegree : Module.finrank F E = g * f := by
    rw [← finitePlacesAbove_sum_ramification_inertia (L := E) v]
    simp [hlocalDegree, g]
  have hf : 0 < f := by
    apply Nat.pos_of_ne_zero
    intro he
    exact (Module.finrank_pos (R := F) (M := E)).ne' (by simp [hdegree, he])
  rw [pairDenominator_twisted_prod _ g f hdegree ζ rfl hf]
  change pairDenominator (a.map fun α => α ^ f) (b.map fun β => (β ^ f)⁻¹) (x ^ f) ^ g = _
  calc
    _ = ∏ _w : FinitePlacesAbove E v,
          pairDenominator (a.map fun α => α ^ f) (b.map fun β => (β ^ f)⁻¹) (x ^ f) := by
        simp only [Finset.prod_const, Finset.card_univ, g]
    _ = _ := Finset.prod_congr rfl fun w _ => by
      rw [spectralPoint_above v w s, ← (hζ w).2]

end Places

section ActualPresentations

variable (F : Type uF) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

/-- An indexed family of the actual unitary cuspidal data used in the pair products. -/
private structure PresentedCusps {ι : Type} (r : ι → ℕ) where
  cusp : ∀ i, CuspidalOperatorRealization F (r i)
  presentation : ∀ i, CuspidalSpectralPresentation.{uF, uV} (cusp i)
  centralUnitary : ∀ i, HasUnitaryCentralCharacter (cusp i)

variable {F}

private def PresentedCusps.classes {ι : Type} {r : ι → ℕ} (A : PresentedCusps F r)
    (i : ι) : PositiveRankCuspidalClass F :=
  PositiveRankCuspidalClass.ofFixedRank (A.cusp i).isoClass

private def PresentedCusps.systems {ι : Type} {r : ι → ℕ} (A : PresentedCusps F r)
    (i : ι) : SpectralSystem (FinitePlace F) (r i + 1) :=
  (A.presentation i).spectralSystem

/-- Use the representatives and actual presentations in the supplied attachment. -/
private theorem exists_presentedCusps {D : IsobaricData F} (hD : D.IsUnitary)
    {s : SpectralSystem (FinitePlace F) D.rank}
    (hs : D.HasSpectralSystem.{uF, uV} s) :
    ∃ (k : ℕ) (r : Fin k → ℕ) (A : PresentedCusps.{uF, uV} F r),
      Finset.univ.val.map A.classes = D ∧
      (SpectralSystem.finiteSum A.systems).SameEulerPolynomials s := by
  obtain ⟨k, σ, hσ, t, ht, hts⟩ := hs
  have hrealize (i : Fin k) :
      ∃ (T : CuspidalOperatorRealization F (σ i).1)
        (P : CuspidalSpectralPresentation.{uF, uV} T),
        PositiveRankCuspidalClass.ofFixedRank T.isoClass = σ i ∧
        P.spectralSystem = t i ∧ HasUnitaryCentralCharacter T := by
    obtain ⟨T, P, hc, hp⟩ := ht i
    have hmem : σ i ∈ D := hσ ▸ Multiset.mem_map_of_mem σ (Finset.mem_univ_val i)
    have hunit := hD (σ i) hmem
    change (σ i).2.toOperatorClass.IsUnitarizable at hunit
    rw [← hc] at hunit
    refine ⟨T, P, ?_, hp, T.hasUnitaryCentralCharacter_of_isUnitarizable hunit⟩
    rw [hc]
    rfl
  choose T P hc hp hunit using hrealize
  let A : PresentedCusps.{uF, uV} F (fun i => (σ i).1) := ⟨T, P, hunit⟩
  have heq : A.systems = t := funext hp
  refine ⟨k, _, A, (Multiset.map_congr rfl fun i _ => hc i).trans hσ, ?_⟩
  rw [heq]
  exact hts

/-- Choose actual dual cusps and spectral presentations in the original factor universe. -/
private theorem PresentedCusps.exists_dual {ι : Type} {r : ι → ℕ}
    (A : PresentedCusps.{uF, uV} F r) :
    ∃ B : PresentedCusps.{uF, uV} F r,
      ∀ i, (B.cusp i).realization.IsContragredientOf (A.cusp i).realization := by
  have hdual (i : ι) :
      ∃ (D : CuspidalOperatorRealization F (r i))
        (_ : CuspidalSpectralPresentation.{uF, uV} D),
        HasUnitaryCentralCharacter D ∧ D.realization.IsContragredientOf (A.cusp i).realization := by
    obtain ⟨D, hd, hu⟩ := cuspidalUnitaryContragredientExistence.{uF} F (r i) (A.cusp i)
      (A.centralUnitary i)
    obtain ⟨P⟩ := cuspidalDualPresentationExistence.{uF, uV, uV}
      F (r i) (A.cusp i) D hd (A.presentation i)
    exact ⟨D, P, hu, hd⟩
  choose D P hu hd using hdual
  exact ⟨⟨D, P, hu⟩, hd⟩

/-- Present each genuine determinant twist, with unitarity inherited from finite order. -/
private def PresentedCusps.twists {ι κ : Type} {r : ι → ℕ} (A : PresentedCusps.{uF, uV} F r)
    (χ : κ → HeckeCharacter F) (hχ : ∀ j, (χ j).HasFiniteOrder) :
    PresentedCusps.{uF, uV} F (fun ji : κ × ι => r ji.2) where
  cusp ji := (A.cusp ji.2).determinantTwist (χ ji.1) (hχ ji.1)
  presentation ji := (A.presentation ji.2).determinantTwist (χ ji.1) (hχ ji.1)
  centralUnitary ji := by
    have hu := (A.cusp ji.2).isUnitarizable_of_hasUnitaryCentralCharacter (A.centralUnitary ji.2)
    exact CuspidalOperatorRealization.hasUnitaryCentralCharacter_of_isUnitarizable _
      (hu.determinantTwist (χ ji.1) (hχ ji.1))

private theorem PresentedCusps.dual_sumSpectra {ι : Type} [Fintype ι] {r : ι → ℕ}
    (A D : PresentedCusps.{uF, uV} F r)
    (hd : ∀ i, (D.cusp i).realization.IsContragredientOf (A.cusp i).realization)
    (v : FinitePlace F)
    (hA : v ∉ SpectralSystem.familyExceptional A.systems)
    (hD : v ∉ SpectralSystem.familyExceptional D.systems) :
    sumSpectra D.systems v hD = (sumSpectra A.systems v hA).map Inv.inv := by
  rw [sumSpectra_eq_sum, sumSpectra_eq_sum, multiset_map_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg Subtype.val ((A.cusp i).eigenvalues_eq_map_inv_of_isContragredientOf
    (D.cusp i) (A.presentation i) (D.presentation i) (hd i) v
    (SpectralSystem.not_mem_exceptional A.systems v hA i)
    (SpectralSystem.not_mem_exceptional D.systems v hD i))

private theorem PresentedCusps.twists_sumSpectra {ι κ : Type} [Fintype ι] {r : ι → ℕ}
    (A : PresentedCusps.{uF, uV} F r) (χ : κ → HeckeCharacter F)
    (hχ : ∀ j, (χ j).HasFiniteOrder) (j : κ) (v : FinitePlace F)
    (hA : v ∉ SpectralSystem.familyExceptional A.systems)
    (hT : ∀ i, v ∉ ((A.twists χ hχ).systems (j, i)).exceptional) :
    ∑ i, (((A.twists χ hχ).systems (j, i)).eigenvalues v (hT i) : Multiset ℂˣ) =
      (sumSpectra A.systems v hA).map (fun α => (χ j).finiteUniformizerValue v * α) := by
  rw [sumSpectra_eq_sum, multiset_map_finset_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- The finite product over constituent pairs is the factor of the aggregate spectra. -/
private theorem PresentedCusps.prod_partialEulerFactor {ι ι₀ κ : Type} [Fintype ι] [Fintype κ]
    {r : ι₀ → ℕ} {t : κ → ℕ} (a : ι → ι₀) (A : PresentedCusps.{uF, uV} F r)
    (B : PresentedCusps.{uF, uV} F t) {S : Finset (FinitePlace F)}
    (hA : ∀ i, (A.presentation (a i)).exceptional ⊆ S)
    (hB : ∀ j, (B.presentation j).exceptional ⊆ S)
    (v : {v : FinitePlace F // v ∉ S}) (s : ℂ) :
    (∏ i, ∏ j, partialEulerFactor (A.presentation (a i)) (B.presentation j) (hA i) (hB j) v s) =
      (pairDenominator
        (∑ i, ((A.systems (a i)).eigenvalues v (fun h => v.2 (hA i h)) : Multiset ℂˣ))
        (∑ j, ((B.systems j).eigenvalues v (fun h => v.2 (hB j h)) : Multiset ℂˣ))
        (RankinSelberg.spectralPoint (residueCardinality v.1) s))⁻¹ := by
  simp only [partialEulerFactor, pairEulerPolynomial_eval, Finset.prod_inv_distrib,
    pairDenominator_sum]
  rfl

/-- Equality of the original mixed-rank classes is the pole condition for pairing
with the chosen contragredient of the second cusp. -/
private theorem isDual_iff_classes {r t : ℕ} (T : CuspidalOperatorRealization F r)
    (U D : CuspidalOperatorRealization F t)
    (hd : D.realization.IsContragredientOf U.realization) :
    (∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
      (hrt ▸ T.realization) D.realization) ↔
      PositiveRankCuspidalClass.ofFixedRank T.isoClass =
        PositiveRankCuspidalClass.ofFixedRank U.isoClass := by
  have hu := CuspidalOperatorRealization.isContragredientOf_symm hd
  constructor
  · rintro ⟨rfl, h⟩
    exact congrArg PositiveRankCuspidalClass.ofFixedRank
      ((T.isoClass_eq_iff U).mpr (h.nonempty_equivalence hu))
  · intro h
    have hrt : r = t := congrArg Sigma.fst h
    subst t
    obtain ⟨e⟩ := (T.isoClass_eq_iff U).mp (PositiveRankCuspidalClass.ofFixedRank_injective r h)
    exact ⟨rfl, (OperatorRealization.isContragredientOf_congr_right e).mpr hu⟩

end ActualPresentations

open Classical in
private def matchCount {α : Type*} (a b : α) : ℕ := if a = b then 1 else 0

private theorem equalPairCount_enum {F : Type uF} [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → PositiveRankCuspidalClass F) (b : κ → PositiveRankCuspidalClass F) :
    IsobaricData.equalConstituentPairCount (Finset.univ.val.map a) (Finset.univ.val.map b) =
      ∑ i, ∑ j, matchCount (a i) (b j) := by
  classical
  unfold IsobaricData.equalConstituentPairCount
  rw [Multiset.map_map]
  change ∑ i, (Finset.univ.val.map b).count (a i) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
    ← Finset.filter_val]
  exact Finset.card_filter _ _

section PairProducts

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {ι κ : Type} [Fintype ι] [Fintype κ] {r : ι → ℕ} {t : κ → ℕ}

private def PresentedCusps.pairFactors (A : PresentedCusps.{0, uV} F r)
    (B : PresentedCusps.{0, uV} F t) {S : Finset (FinitePlace F)}
    (hA : ∀ i, (A.presentation i).exceptional ⊆ S)
    (hB : ∀ j, (B.presentation j).exceptional ⊆ S) (p : ι × κ) :
    {v : FinitePlace F // v ∉ S} → ℂ → ℂ :=
  partialEulerFactor (A.presentation p.1) (B.presentation p.2) (hA p.1) (hB p.2)

omit [Fintype ι] [Fintype κ] in
/-- On the full half-plane of absolute convergence each constituent pair has
an unordered Euler product. -/
private theorem PresentedCusps.multipliable_pairFactors (A : PresentedCusps.{0, uV} F r)
    (B : PresentedCusps.{0, uV} F t) {S : Finset (FinitePlace F)}
    (hA : ∀ i, (A.presentation i).exceptional ⊆ S)
    (hB : ∀ j, (B.presentation j).exceptional ⊆ S) (p : ι × κ) (s : ℂ) (hs : 1 < s.re) :
    Multipliable (fun v => A.pairFactors B hA hB p v s) :=
  (cuspidalPairAbsoluteConvergence F _ _ _ _ (A.centralUnitary p.1) (B.centralUnitary p.2)
    (A.presentation p.1) (B.presentation p.2) S _ _ s hs).2.2.multipliable

/-- Choose a continuation for every pair and compute its order from the original
classes. Agreement with the partial products holds on a common right half-plane. -/
private theorem PresentedCusps.exists_pairFunctions
    (hboundary : CuspidalPairBoundaryNonvanishingStatement.{0,uV})
    (A : PresentedCusps.{0,uV} F r) (B D : PresentedCusps.{0,uV} F t)
    (hd : ∀ j, (D.cusp j).realization.IsContragredientOf (B.cusp j).realization)
    {S : Finset (FinitePlace F)} (hA : ∀ i, (A.presentation i).exceptional ⊆ S)
    (hD : ∀ j, (D.presentation j).exceptional ⊆ S) :
    ∃ L : ι × κ → ℂ → ℂ, (∀ p, Meromorphic (L p)) ∧
      (∀ᶠ ρ : ℝ in atTop, ∀ p s, ρ ≤ s.re →
        HasProd (fun v => A.pairFactors D hA hD p v s) (L p s)) ∧
      ∀ p : ι × κ, meromorphicOrderAt (L p) 1 =
        ((-(matchCount (A.classes p.1) (B.classes p.2) : ℤ)) : WithTop ℤ) := by
  classical
  have hex (p : ι × κ) := (hboundary F _ _ (A.cusp p.1) (D.cusp p.2)
    (A.centralUnitary p.1) (D.centralUnitary p.2) (A.presentation p.1) (D.presentation p.2)
    S (hA p.1) (hD p.2)).1
  choose L hL using hex
  refine ⟨L, fun p => meromorphicOn_univ.mp (hL p).1, Filter.eventually_all.mpr ?_, ?_⟩
  · intro p
    obtain ⟨σ, hσ⟩ := (hL p).2
    filter_upwards [eventually_gt_atTop σ] with ρ hρ s hs
    exact (hσ s (hρ.trans_le hs)).2
  · intro p
    have ho := cuspidalPartialPairOrderOne F _ _ _ _ (A.centralUnitary p.1) (D.centralUnitary p.2)
      (A.presentation p.1) (D.presentation p.2) S _ _ (L p) (hL p)
    have he := isDual_iff_classes (A.cusp p.1) (B.cusp p.2) (D.cusp p.2) (hd p.2)
    by_cases h : A.classes p.1 = B.classes p.2
    · simpa [matchCount, h] using ho.1 (he.mpr h)
    · simpa [matchCount, h] using ho.2 (fun hc => h (he.mp hc))

/-- The factor over all original pairs upstairs uses the inverse spectrum of
its second family. -/
private theorem PresentedCusps.prod_pairFactors_dual (A : PresentedCusps.{0,uV} F r)
    (B D : PresentedCusps.{0,uV} F t)
    (hd : ∀ j, (D.cusp j).realization.IsContragredientOf (B.cusp j).realization)
    {S : Finset (FinitePlace F)} (hA : ∀ i, (A.presentation i).exceptional ⊆ S)
    (hD : ∀ j, (D.presentation j).exceptional ⊆ S) (v : {v : FinitePlace F // v ∉ S}) (s : ℂ)
    (ha : v.1 ∉ SpectralSystem.familyExceptional A.systems)
    (hb : v.1 ∉ SpectralSystem.familyExceptional B.systems)
    (hdv : v.1 ∉ SpectralSystem.familyExceptional D.systems) :
    (∏ p, A.pairFactors D hA hD p v s) =
      (pairDenominator (sumSpectra A.systems v.1 ha) ((sumSpectra B.systems v.1 hb).map Inv.inv)
        (RankinSelberg.spectralPoint (residueCardinality v.1) s))⁻¹ := by
  rw [← B.dual_sumSpectra D hd v.1 hb hdv, Fintype.prod_prod_type]
  exact PresentedCusps.prod_partialEulerFactor id A D hA hD v s

/-- Downstairs the genuine twisted cusps give the product over norm-character
powers of the scaled first spectrum, paired with the inverse second spectrum. -/
private theorem PresentedCusps.prod_pairFactors_twists (A : PresentedCusps.{0,uV} F r)
    (B D : PresentedCusps.{0,uV} F t)
    (hd : ∀ j, (D.cusp j).realization.IsContragredientOf (B.cusp j).realization)
    (η : HeckeCharacter F) {d : ℕ} (hχ : ∀ k : Fin d, (η ^ (k : ℕ)).HasFiniteOrder)
    {S : Finset (FinitePlace F)}
    (hT : ∀ p, ((A.twists (fun k : Fin d => η ^ (k : ℕ)) hχ).presentation p).exceptional ⊆ S)
    (hD : ∀ j, (D.presentation j).exceptional ⊆ S) (v : {v : FinitePlace F // v ∉ S}) (s : ℂ)
    (ha : v.1 ∉ SpectralSystem.familyExceptional A.systems)
    (hb : v.1 ∉ SpectralSystem.familyExceptional B.systems)
    (hdv : v.1 ∉ SpectralSystem.familyExceptional D.systems) :
    (∏ p, (A.twists (fun k : Fin d => η ^ (k : ℕ)) hχ).pairFactors D hT hD p v s) =
      (∏ k : Fin d, pairDenominator
        ((sumSpectra A.systems v.1 ha).map fun α => η.finiteUniformizerValue v.1 ^ (k : ℕ) * α)
        ((sumSpectra B.systems v.1 hb).map Inv.inv)
        (RankinSelberg.spectralPoint (residueCardinality v.1) s))⁻¹ := by
  let χ (k : Fin d) := η ^ (k : ℕ)
  let T := A.twists χ hχ
  rw [← B.dual_sumSpectra D hd v.1 hb hdv, ← Finset.prod_inv_distrib]
  simp only [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hval : (χ k).finiteUniformizerValue v.1 = η.finiteUniformizerValue v.1 ^ (k : ℕ) :=
    ContinuousMonoidHom.pow_apply η _ _
  rw [← hval, ← A.twists_sumSpectra χ hχ k v.1 ha (fun i h => v.2 (hT (k,i) h))]
  exact PresentedCusps.prod_partialEulerFactor (fun i => (k,i)) T D (fun i => hT (k,i)) hD v s

end PairProducts

/-- Reindex the upstairs product by the finite fibres of the map on places. -/
private theorem groupedProducts {I J X Y : Type*} [Fintype I] [Fintype J]
    {W : X → Type*} [∀ v, Fintype (W v)] (e : (Σ v, W v) ≃ Y)
    (l : I → X → ℂ) (m : J → Y → ℂ) (L : I → ℂ) (M : J → ℂ)
    (hl : ∀ i, HasProd (l i) (L i)) (hm : ∀ j, HasProd (m j) (M j))
    (hlocal : ∀ v, (∏ i, l i v) = ∏ w : W v, ∏ j, m j (e ⟨v,w⟩)) :
    (∏ i, L i) = ∏ j, M j := by
  have htop := hasProd_prod (s := Finset.univ) (fun j _ => hm j)
  have hsigma := e.hasProd_iff.mpr htop
  have hgroup := hsigma.sigma (fun v => hasProd_fintype (fun w : W v => ∏ j, m j (e ⟨v,w⟩)))
  have hbase := hasProd_prod (s := Finset.univ) (fun i _ => hl i)
  rw [funext hlocal] at hbase
  exact hbase.unique hgroup

/-- Compare the two meromorphic products by first grouping the absolutely
convergent Euler products throughout the half-plane `1 < re s`. -/
private theorem sum_orders_eq_of_groupedProducts {I J X Y : Type*} [Fintype I] [Fintype J]
    {W : X → Type*} [∀ v, Fintype (W v)] (e : (Σ v, W v) ≃ Y)
    (l : I → X → ℂ → ℂ) (m : J → Y → ℂ → ℂ) (L : I → ℂ → ℂ) (M : J → ℂ → ℂ)
    (hl : ∀ i s, 1 < s.re → Multipliable (fun v => l i v s))
    (hm : ∀ j s, 1 < s.re → Multipliable (fun w => m j w s))
    (hlocal : ∀ v s, (∏ i, l i v s) = ∏ w : W v, ∏ j, m j (e ⟨v,w⟩) s)
    (hL : ∀ i, Meromorphic (L i)) (hM : ∀ j, Meromorphic (M j))
    (hlL : ∀ᶠ ρ : ℝ in atTop, ∀ i s, ρ ≤ s.re → HasProd (fun v => l i v s) (L i s))
    (hmM : ∀ᶠ ρ : ℝ in atTop, ∀ j s, ρ ≤ s.re → HasProd (fun w => m j w s) (M j s)) :
    (∑ i, meromorphicOrderAt (L i) 1) = ∑ j, meromorphicOrderAt (M j) 1 := by
  have hprod (s : ℂ) (hs : 1 < s.re) :
      (∏ i, ∏' v, l i v s) = ∏ j, ∏' w, m j w s :=
    groupedProducts e _ _ _ _ (fun i => (hl i s hs).hasProd) (fun j => (hm j s hs).hasProd)
      (fun v => hlocal v s)
  obtain ⟨ρ, ⟨hlρ, hmρ⟩, hρ⟩ := ((hlL.and hmM).and (eventually_gt_atTop 1)).exists
  have heq (s : ℂ) (hs : ρ < s.re) : (∏ i, L i s) = ∏ j, M j s :=
    (Finset.prod_congr rfl fun i _ => (hlρ i s hs.le).tprod_eq.symm).trans
      ((hprod s (hρ.trans hs)).trans (Finset.prod_congr rfl fun j _ => (hmρ j s hs.le).tprod_eq))
  have hg := FunctionalEquationComparison.eq_on_halfplane_meromorphicEq
    (fun s => MeromorphicAt.fun_prod (fun i _ => hL i s))
    (fun s => MeromorphicAt.fun_prod (fun j _ => hM j s)) heq
  simpa only [meromorphicOrderAt_fun_prod (fun i _ => hL i 1),
    meromorphicOrderAt_fun_prod (fun j _ => hM j 1)] using meromorphicOrderAt_congr (hg 1)

open WeakInductionPairLog (placesOver placesOverEquiv mem_placesOver placesUnder)

private theorem exists_common_omitted {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] {G : FinitePlace F → Prop} (hgood : ∀ᶠ v in cofinite, G v)
    (T : Finset (FinitePlace F)) (U : Finset (FinitePlace E)) :
    ∃ S : Finset (FinitePlace F), T ⊆ S ∧ U ⊆ placesOver E S ∧ ∀ v ∉ S, G v := by
  classical
  have hbad := eventually_cofinite.mp hgood
  let S := hbad.toFinset ∪ (T ∪ placesUnder (F := F) U)
  refine ⟨S, fun v hv => Finset.mem_union_right _ (Finset.mem_union_left _ hv), ?_, ?_⟩
  · intro w hw
    apply mem_placesOver.mpr
    exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))
  · intro v hv
    by_contra hn
    exact hv (Finset.mem_union_left _ (hbad.mem_toFinset.mpr hn))

set_option maxHeartbeats 2000000 in
/-- The order comparison for two supplied weak base changes, using the boundary
continuations over their respective fields. -/
private theorem pairMultiplicity_of_boundary
    (hbase : CuspidalPairBoundaryNonvanishingStatement.{0,uV})
    (hext : CuspidalPairBoundaryNonvanishingStatement.{0,uW}) :
    CyclicWeakBaseChangePairMultiplicityUniverseZeroStatement.{uV,uW} := by
  classical
  intro F E _ _ _ _ _ _ _ _ _ η hη DF DF' DE DE' hDF hDF' hDE hDE' hbc hbc'
  obtain ⟨hr, s, z, hs, hz, hpow⟩ := hbc
  obtain ⟨hr', s', z', hs', hz', hpow'⟩ := hbc'
  obtain ⟨a, rA, A, hAcl, hAs⟩ := exists_presentedCusps hDF hs
  obtain ⟨b, rB, B, hBcl, hBs⟩ := exists_presentedCusps hDF' hs'
  obtain ⟨c, rC, C, hCcl, hCs⟩ := exists_presentedCusps hDE hz
  obtain ⟨e, rG, G, hGcl, hGs⟩ := exists_presentedCusps hDE' hz'
  obtain ⟨D, hdualF⟩ := B.exists_dual
  obtain ⟨H, hdualE⟩ := G.exists_dual
  let d := Module.finrank F E
  let χ (k : Fin d) : HeckeCharacter F := η ^ (k : ℕ)
  have finiteOrder (i : ℕ) : (η ^ i).HasFiniteOrder :=
    HeckeCharacter.IsTrivialOnNorm.hasFiniteOrder E (by
      intro x
      rw [ContinuousMonoidHom.pow_apply, hη.isTrivialOnNorm x, one_pow])
  let T := A.twists χ (fun k => finiteOrder k)
  have hgoodA := eventually_attachedPower A.systems C.systems hr hAs hCs hpow
  have hgoodB := eventually_attachedPower B.systems G.systems hr' hBs hGs hpow'
  have horder := HeckeCharacter.cyclicNormKernelUnramifiedOrder F E η hη
  obtain ⟨S, hdown, hup, hgood⟩ := exists_common_omitted (E := E)
    ((hgoodA.and hgoodB).and horder)
    (SpectralSystem.familyExceptional T.systems ∪ SpectralSystem.familyExceptional D.systems)
    (SpectralSystem.familyExceptional C.systems ∪ SpectralSystem.familyExceptional H.systems)
  have hT (i) : (T.presentation i).exceptional ⊆ S :=
    (SpectralSystem.exceptional_subset_family T.systems i).trans (Finset.subset_union_left.trans hdown)
  have hD (j) : (D.presentation j).exceptional ⊆ S :=
    (SpectralSystem.exceptional_subset_family D.systems j).trans (Finset.subset_union_right.trans hdown)
  have hC (i) : (C.presentation i).exceptional ⊆ placesOver E S :=
    (SpectralSystem.exceptional_subset_family C.systems i).trans (Finset.subset_union_left.trans hup)
  have hH (j) : (H.presentation j).exceptional ⊆ placesOver E S :=
    (SpectralSystem.exceptional_subset_family H.systems j).trans (Finset.subset_union_right.trans hup)
  let l := T.pairFactors D hT hD
  let m := C.pairFactors H hC hH
  have hlocal (v : {v : FinitePlace F // v ∉ S}) (s₀ : ℂ) :
      (∏ p, l p v s₀) = ∏ w : FinitePlacesAbove E v.1, ∏ p, m p (placesOverEquiv E S ⟨v,w⟩) s₀ := by
    obtain ⟨⟨⟨ha, hc, hAC⟩, ⟨hb, hg, hBG⟩⟩, _, hηv⟩ := hgood v.1 v.2
    have hdv : v.1 ∉ SpectralSystem.familyExceptional D.systems :=
      fun h => v.2 (hdown (Finset.mem_union_right _ h))
    change (∏ p, T.pairFactors D hT hD p v s₀) = _
    rw [A.prod_pairFactors_twists B D hdualF η (fun k : Fin d => finiteOrder k)
      hT hD v s₀ ha hb hdv, pairDenominator_places v.1 _ hηv _ _ s₀, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    let u := placesOverEquiv E S ⟨v,w⟩
    have hhu : u.1 ∉ SpectralSystem.familyExceptional H.systems :=
      fun h => u.2 (hup (Finset.mem_union_right _ h))
    change _ = ∏ p, C.pairFactors H hC hH p u s₀
    rw [C.prod_pairFactors_dual G H hdualE hC hH u s₀ (hc w) (hg w) hhu]
    change _ = (pairDenominator (sumSpectra C.systems w.1 (hc w))
      ((sumSpectra G.systems w.1 (hg w)).map Inv.inv)
      (RankinSelberg.spectralPoint (residueCardinality w.1) s₀))⁻¹
    rw [hAC w, hBG w, Multiset.map_map]
    rfl
  obtain ⟨L, hL, hlL, hLo⟩ := T.exists_pairFunctions hbase B D hdualF hT hD
  obtain ⟨M, hM, hmM, hMo⟩ := C.exists_pairFunctions hext G H hdualE hC hH
  have ho := sum_orders_eq_of_groupedProducts (placesOverEquiv E S) l m L M
    (T.multipliable_pairFactors D hT hD) (C.multipliable_pairFactors H hC hH)
    hlocal hL hM hlL hmM
  have hcounts : (∑ p : (Fin d × Fin a) × Fin b, matchCount (T.classes p.1) (B.classes p.2)) =
      ∑ p : Fin c × Fin e, matchCount (C.classes p.1) (G.classes p.2) := by
    have hsum {ι : Type} [Fintype ι] (count : ι → ℕ) :
        (∑ i, -(↑(count i : ℤ) : WithTop ℤ)) =
          (↑(-Int.ofNat (∑ i, count i)) : WithTop ℤ) := by
      simp only [← WithTop.LinearOrderedAddCommGroup.coe_neg]
      rw [← WithTop.coe_sum Finset.univ (fun i => -(count i : ℤ)), Finset.sum_neg_distrib]
      exact congrArg (fun z : ℤ => (↑(-z) : WithTop ℤ)) (Nat.cast_sum Finset.univ count).symm
    rw [Finset.sum_congr rfl (fun p _ => hLo p), Finset.sum_congr rfl (fun p _ => hMo p),
      hsum (fun p : (Fin d × Fin a) × Fin b => matchCount (T.classes p.1) (B.classes p.2)),
      hsum (fun p : Fin c × Fin e => matchCount (C.classes p.1) (G.classes p.2))] at ho
    exact Int.ofNat.inj (neg_inj.mp (WithTop.coe_inj.mp ho))
  let twist (k : ℕ) := fun c : PositiveRankCuspidalClass F => c.determinantTwist (η ^ k) (finiteOrder k)
  change (∑ k ∈ Finset.range d, IsobaricData.equalConstituentPairCount (DF.map (twist k)) DF') = _
  rw [← Fin.sum_univ_eq_sum_range (fun k => IsobaricData.equalConstituentPairCount
    (DF.map (twist k)) DF')]
  rw [← hAcl, ← hBcl, ← hCcl, ← hGcl]
  simp only [Multiset.map_map, equalPairCount_enum, Function.comp_apply]
  have htw (k : Fin d) (i : Fin a) : T.classes (k,i) = twist k (A.classes i) := rfl
  simpa only [Fintype.sum_prod_type, htw] using hcounts

/-- The constituent-pair multiplicity formula for cyclic weak base change over
number fields in `Type`, with independent spectral universes. -/
theorem cyclicWeakBaseChangePairMultiplicityUniverseZero :
    CyclicWeakBaseChangePairMultiplicityUniverseZeroStatement.{uV,uW} :=
  pairMultiplicity_of_boundary cuspidalPairBoundaryNonvanishingUniverseZero.{uV}
    cuspidalPairBoundaryNonvanishingUniverseZero.{uW}

end Langlands.Automorphic.Unramified
