import Langlands.Representation.RankinSelberg.LocalFieldUnitaryGenericSelfPairTemperedStatement
import Langlands.Representation.RankinSelberg.LocalFieldTemperedSelfPairSupercuspidalityProof
import Langlands.Representation.RankinSelberg.PadicTemperedTypePremises
import Langlands.AllField.Representation.RankinSelberg.TemperedTypeLFactorProof
import Langlands.Representation.Classification.LocalFieldUnitaryGenericExhaustionProof
import Langlands.Representation.Classification.SupercuspidalInductionTransports
import Langlands.Representation.Parabolic.WholeLeviConjugacyProof
import Langlands.Representation.Filtration.IrreducibleExactComparison
import Langlands.Representation.EquivalencePullback
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Temperedness from the self-pair L-polynomial of a unitary generic representation

Hermitian symmetry pairs each negative inducing exponent with its opposite on an isomorphic
square-integrable block. The Rankin–Selberg product formula carries the resulting shifted
self-pair root to the full denominator. Nonvanishing in the open unit disk then forces all
exponents to vanish.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RankinSelberg

open Classification GeneralLinear HarmonicAnalysis MeasureTheory _root_.Polynomial
open Cohomology.HyperextAbutment (equivComp)
open AllField.RankinSelberg (TemperedTypeDatum temperedTypeLPolynomialData
  temperedTypeLPolynomial_product)

universe u uV

section Canonical

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance unitaryGenericSelfPairTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance unitaryGenericSelfPairValuation : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance unitaryGenericSelfPairLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance unitaryGenericSelfPairGroup (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

private theorem tempered_of_squareIntegrable {n : ℕ} {V : Type uV}
    [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GeneralLinear n F.Carrier) V}
    (h : F.canonicalTopologicalData.IsSquareIntegrable π) :
    F.canonicalTopologicalData.IsTempered π := by
  let := F.canonicalTopologicalData.centralQuotientMeasurableSpace n
  have := F.canonicalTopologicalData.centralQuotientBorelSpace n
  intro μ _
  exact isTemperedModCenter_of_squareIntegrable μ (h μ)

set_option maxHeartbeats 800000 in
/-- A matched square-integrable pair twisted by the same real exponent `a` contributes
its untwisted self-pair root to the twisted denominator at `q^(2a)`. -/
private theorem matchedTwist_eval_zero
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {m n : ℕ} (hm : 0 < m) (h : m = n)
    (δ : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear m F.Carrier))
    (η : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear n F.Carrier))
    (hi : δ.IsIrreducible)
    (hsq : F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hiso : Nonempty ((h ▸ δ) ≅ η)) (a : ℝ) {Q : ℂ[X]}
    (hQ : AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν.val
      (realPowerTwist (F.canonicalTopologicalData.determinantNorm m) a δ.representation)
      (realPowerTwist (F.canonicalTopologicalData.determinantNorm n) a
        (η.representation.comp (GeneralLinear.inverseTranspose n F.Carrier).toMonoidHom)) Q) :
    Q.eval ((F.canonicalTopologicalData.residueCardinality : ℂ) ^ ((2 * a : ℝ) : ℂ)) = 0 := by
  let T := F.canonicalTopologicalData
  subst n
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  obtain ⟨iso⟩ := hiso
  let E := (equivComp (SmoothRep.equivOfIso iso.symm)
    (GeneralLinear.inverseTranspose (r + 1) F.Carrier).toMonoidHom).trans
    (inverseTransposeSmoothDualEquiv F δ.representation hsq.isAdmissible hi)
  have hiDual := (δ.isIrreducible_contragredient_iff
    (compactOpen_cofinal F T (r + 1)) hsq.isAdmissible).mpr hi
  have hsqDual := T.isSquareIntegrable_smoothContragredient δ.representation hsq
  let d := analyticTemperedLPolynomialData F ψ ν δ.representation
    (smoothContragredient δ.representation) hi (tempered_of_squareIntegrable F hsq)
      hiDual (tempered_of_squareIntegrable F hsqDual)
  have hroot := squareIntegrable_selfPair_isRoot_one.{u,uV} F ψ ν hm δ hi hsq d.spec
  have hQ' : IsPadicSymmetricLPolynomial F ψ ν.val
      (realPowerTwist (T.determinantNorm (r + 1)) a δ.representation)
      (realPowerTwist (T.determinantNorm (r + 1)) a (smoothContragredient δ.representation)) Q :=
    (IsPadicSymmetricLPolynomial.congr_equiv (Representation.Equiv.refl _)
      (twistEquiv (T.determinantPowerCharacter (r + 1) a) E)).mp hQ
  rw [hQ'.unique (realPowerTwistLPolynomial F ψ ν _ _ d.spec a a)]
  simp only [eval_comp, eval_mul, eval_C, eval_X]
  have hq : (T.residueCardinality : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_trans Nat.zero_lt_one T.residueCardinality_gt_one).ne'
  rw [← mul_assoc, ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq,
    show -(a : ℂ) + -(a : ℂ) + ((2 * a : ℝ) : ℂ) = 0 by push_cast; ring,
    Complex.cpow_zero]
  exact hroot

set_option maxHeartbeats 1800000 in
private theorem padicUnitaryGenericSelfPairTempered {r : ℕ} {V : Type uV}
    [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V)
    (hi : π.IsIrreducible) (hadm : IsAdmissible π) (hu : IsUnitarizable π)
    (ψg : UnitaryAdditiveCharacter F.Carrier) (hg : Whittaker.IsGeneric ψg r π)
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) {P : ℂ[X]}
    (hP : IsPadicSymmetricLPolynomial F ψ ν π (smoothContragredient π) P)
    (hfree : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) : F.canonicalTopologicalData.IsTempered π := by
  classical
  let T := F.canonicalTopologicalData
  let A : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear (r + 1) F.Carrier) :=
    SmoothRep.of (universeLiftRepresentation.{u} π)
      ((isSmooth_universeLift_iff π).mpr hadm.1)
  let liftEquiv := universeLiftEquiv.{u} π
  have hAg : Whittaker.IsGeneric ψg r A.representation :=
    (Whittaker.isGeneric_iff_of_equiv ψg r liftEquiv).mp hg
  obtain ⟨B, δ, s, ⟨hδ, _, hsym⟩, ⟨iso⟩⟩ :=
    unitaryGenericExhaustion.{u, uV} F T r ψg A hAg ⟨hu.some.ofEquiv liftEquiv.symm⟩
  let e := liftEquiv.trans (SmoothRep.equivOfIso iso)
  -- Sort the inducing exponents in decreasing order for the product formula.
  let σ := Tuple.sort (fun i => -s i)
  let d : TemperedTypeDatum.{u, max u uV} (F := F.Carrier) (r + 1) := {
    shape := B.permute σ
    blocks i := δ (σ i)
    irreducible i := (hδ (σ i)).1
    tempered i := tempered_of_squareIntegrable F (hδ (σ i)).2.2
    whittaker χ i := PadicTemperedType.temperedRankWhittaker F (B.positive (σ i)) χ
      (δ (σ i)).representation (hδ (σ i)).1
      (tempered_of_squareIntegrable F (hδ (σ i)).2.2)
    exponent i := s (σ i)
    antitone := fun _ _ hij => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -s i) hij) }
  let τ := T.twistedBlocks B δ s
  have hτI (i : Fin B.length) : (τ i).IsIrreducible :=
    (isIrreducible_twist_iff _ _).mpr (hδ i).1
  have hτA (i : Fin B.length) : (τ i).IsAdmissible :=
    (isAdmissible_twist_iff _ _ (T.isOpen_ker_determinantPowerCharacter (B.size i) (s i))).mpr
      (hδ i).2.2.isAdmissible
  obtain ⟨esort⟩ := RepresentationExactComparison.nonempty_equiv_of_sameFactors _ _
    (LengthTwo.isIrreducible_of_equiv e hi)
    (Parabolic.WholeLeviConjugacyProof.permutedProducts F T (Nat.succ_pos r) B σ τ hτI hτA)
  obtain ⟨efield⟩ := nonempty_equiv_toLocalFieldData_normalizedProductInduced T (B.permute σ)
    (fun i => (τ (σ i)).representation)
  let E : π.Equiv d.standardModule := (e.trans esort).trans efield
  let ED : (smoothContragredient π).Equiv d.inverseTranspose.standardModule :=
    ((inverseTransposeSmoothDualEquiv F π hadm hi).symm.trans
      (equivComp E (GeneralLinear.inverseTranspose (r + 1) F.Carrier).toMonoidHom)).trans
      d.inverseTransposeStandardModuleEquiv
  obtain ⟨ν₀⟩ := HighlyRamified.nonempty_selfDualHaar F ψ
  let c := temperedTypeLPolynomialData ψ ν₀ d d.inverseTranspose
  have hP' : IsPadicSymmetricLPolynomial F ψ ν₀.val d.standardModule
      d.inverseTranspose.standardModule c.inducedPolynomial := c.induced_spec
  have hprod : P = ∏ i, ∏ j, c.blockPolynomial i j :=
    (((IsPadicSymmetricLPolynomial.congr_equiv E ED).mp hP).unique_of_measure hP').trans
      (temperedTypeLPolynomial_product (PadicTemperedType.temperedPoleBound F)
        (PadicTemperedType.inducedTailLFactorAt F) (PadicTemperedType.inducedTailLFactorAt F)
        ψ ν₀ d d.inverseTranspose c.induced_spec c.block_spec)
  obtain ⟨perm, hrank, hmatch⟩ := hsym
  have hnonneg (i : Fin B.length) : 0 ≤ s i := by
    by_contra! hneg
    -- Locate the two matching blocks in the sorted datum and its reverse.
    let a := σ.symm i
    let b := (σ.symm (perm i)).rev
    have ha : σ a = i := σ.apply_symm_apply _
    have hb : σ b.rev = perm i := by simp [b]
    have matched (x y : Fin B.length) (hx : x = i) (hy : y = perm i) :
        ∃ h : B.size x = B.size y, Nonempty ((h ▸ δ x) ≅ δ y) := by
      subst x
      subst y
      exact ⟨hrank i, (hmatch i).2⟩
    obtain ⟨hrank', hiso⟩ := matched (σ a) (σ b.rev) ha hb
    have hsexp : -s (σ b.rev) = s (σ a) := by simpa only [ha, hb] using (hmatch i).1.symm
    have hQ := c.block_spec a b
    change AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν₀.val
      (realPowerTwist (T.determinantNorm (B.size (σ a))) (s (σ a)) (δ (σ a)).representation)
      (realPowerTwist (T.determinantNorm (B.size (σ b.rev))) (-s (σ b.rev))
        ((δ (σ b.rev)).representation.comp
          (GeneralLinear.inverseTranspose (B.size (σ b.rev)) F.Carrier).toMonoidHom))
      (c.blockPolynomial a b) at hQ
    rw [hsexp] at hQ
    let z : ℂ := (T.residueCardinality : ℂ) ^ ((2 * s i : ℝ) : ℂ)
    have hz : ‖z‖ < 1 := by
      dsimp only [z]
      rw [Complex.norm_cpow_real, Complex.norm_natCast]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast T.residueCardinality_gt_one)
        (by linarith)
    have hzero : (c.blockPolynomial a b).eval z = 0 := by
      have hx := matchedTwist_eval_zero.{u,uV} F ψ ν₀ (B.positive (σ a)) hrank'
        (δ (σ a)) (δ (σ b.rev)) (hδ (σ a)).1 (hδ (σ a)).2.2 hiso (s (σ a)) hQ
      simpa only [z, ha] using hx
    apply hfree z hz
    rw [hprod, eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) hzero
  have hs (i : Fin B.length) : s i = 0 := by
    have h := hnonneg (perm i)
    have h' := (hmatch i).1
    linarith [hnonneg i]
  let E₀ := e.trans (SmoothRep.equivOfIso (T.twistedProductInducedZeroIso B δ s hs))
  exact (T.isTempered_iff_of_equiv E₀).mpr
    (squareIntegrableBlockInduction.{u, uV} F T (r + 1) (Nat.succ_pos r) B δ
      (fun i => ⟨(hδ i).1, (hδ i).2.2, (hδ i).2.1⟩)).2.2

end Canonical

private theorem topologicalDataUnitaryGenericSelfPairTempered {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (S : F.TopologicalData) (r : ℕ) :
    letI := S.topology
    letI := S.valuativeRel
    letI := S.localField
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V),
      π.IsIrreducible → IsAdmissible π → IsUnitarizable π →
      ∀ ψg : UnitaryAdditiveCharacter F.Carrier, Whittaker.IsGeneric ψg r π →
      ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
        (ν : letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier) (P : ℂ[X]),
        AllField.RankinSelberg.IsPadicRankLPolynomial ψ ν π (smoothContragredient π) P →
        (∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) → BaseChange.IsTemperedRep π := by
  obtain rfl := S.eq_canonicalTopologicalData
  intro V _ _ π hi hadm hu ψg hg ψ ν P hP hfree
  exact padicUnitaryGenericSelfPairTempered F π hi hadm hu ψg hg ψ ν hP hfree

/-- A pole-free self-pair on the open unit disk forces a unitary generic representation
of `GL_n` over a characteristic-zero nonarchimedean local field to be tempered. -/
theorem localFieldUnitaryGenericSelfPairTempered :
    LocalFieldUnitaryGenericSelfPairTemperedStatement.{u, uV} := by
  intro K _ _ _ _ _ n V _ _ π hi hadm hu hg
  obtain ⟨r, hr, ψg, hg⟩ := hg
  subst n
  rw [comp_reindex_finCongr_self] at hg
  exact topologicalDataUnitaryGenericSelfPairTempered (CharZeroLocalField.padicField K)
    (CharZeroLocalField.topologicalData K) r V π hi hadm hu ψg hg

end Langlands.RankinSelberg
