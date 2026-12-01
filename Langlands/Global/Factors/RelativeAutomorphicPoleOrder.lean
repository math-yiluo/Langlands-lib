import Langlands.VirtualRepresentation.Supercuspidal.UnitarySupportInduction
import Langlands.Global.Factors.RelativePairLFactorProduct
import Langlands.Global.Factors.RelativePoleOrderAnalytic
import Langlands.Representation.RankinSelberg.SupercuspidalPairPoleOrder
import Langlands.VirtualRepresentation.Supercuspidal.UnitarySupportDual
import Langlands.Representation.CuspidalSupport.RationalSummandEndCenterReduction
import Langlands.Representation.Classification.SquareIntegrableBlockInductionProof
import Langlands.Global.Factors.TemperedPoleRegions

/-!
# Pole orders at `s = 0` of pair L-factors of unitary supercuspidal classes

For a self-dual measure, the JPSS pair L-polynomial of two unitary supercuspidal
basis classes `a`, `b` has `1` as a root of multiplicity `1` when `a` is the
contragredient of `b`, and `0` otherwise. In unequal ranks this is JPSS 1983,
Proposition (8.1)(i). In equal ranks it is (8.1)(ii), whose printed condition
`π ⊗ α^{-u} ≃ σ` lacks a contragredient; the condition used is
`π ⊗ α^{-u} ≃ σ̃`, as stated in Henniart 2002, §3.3, printed p.598. Extended
bilinearly: the order at `X = 1` of the virtual pair L-factor `L(s, x × y)` is
minus the coefficient pairing of `x` with the contragredient of `y`.
-/

noncomputable section

set_option autoImplicit false

universe uF uV

open Polynomial

namespace Langlands.VirtualRepresentation.PadicSupercuspidal

open Langlands.RankinSelberg Langlands.Global.PoleComparison

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

private local instance relativeAutomorphicPoleOrderTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

/-- Two unitary supercuspidal classes of equal rank, one the contragredient of the
other, in terms of representatives. -/
theorem mk_eq_unitaryContragredientBasisEquiv_iff {r : ℕ}
    (A B : GeneralLinear.SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r + 1))
    (hA : Supercuspidal.IsUnitaryClass F.Carrier ⟨r.succPNat, A.isoClass⟩)
    (hB : Supercuspidal.IsUnitaryClass F.Carrier ⟨r.succPNat, B.isoClass⟩) :
    ((⟨⟨r.succPNat, A.isoClass⟩, hA⟩ : UnitaryBasis.{uF, uV} F) =
      unitaryContragredientBasisEquiv F ⟨⟨r.succPNat, B.isoClass⟩, hB⟩) ↔
    letI := F.canonicalTopologicalData.generalLinearTopologicalGroup (r + 1)
    Nonempty (A.obj.representation.Equiv (smoothContragredient B.obj.representation)) := by
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup (r + 1)
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup (r.succPNat : ℕ)
  have h : (unitaryContragredientBasisEquiv F ⟨⟨r.succPNat, B.isoClass⟩, hB⟩).val =
      ⟨r.succPNat, GeneralLinear.SupercuspidalClass.contragredient
        (GeneralLinear.compactOpen_cofinal F F.canonicalTopologicalData (r.succPNat : ℕ))
        (F.canonicalTopologicalData.supercuspidalContragredientClosed
          GeneralLinear.supercuspidalContragredient (r.succPNat : ℕ)) B.isoClass⟩ := rfl
  rw [Subtype.ext_iff, h]
  dsimp only
  refine Sigma.mk.inj_iff.trans ⟨fun hh => ?_, fun hh => ⟨rfl, ?_⟩⟩
  · have h2 : A.isoClass = GeneralLinear.SupercuspidalClass.contragredient
        (GeneralLinear.compactOpen_cofinal F F.canonicalTopologicalData (r + 1))
        (F.canonicalTopologicalData.supercuspidalContragredientClosed
          GeneralLinear.supercuspidalContragredient (r + 1)) B.isoClass := eq_of_heq hh.2
    obtain ⟨e⟩ :=
      (GeneralLinear.SupercuspidalClass.contragredient_isoClass_eq_isoClass_iff _ _ B A).mp
        h2.symm
    exact ⟨e.symm⟩
  · obtain ⟨e⟩ := hh
    exact heq_of_eq
      ((GeneralLinear.SupercuspidalClass.contragredient_isoClass_eq_isoClass_iff _ _ B A).mpr
        ⟨e.symm⟩).symm

variable {ψ : Correspondence.NontrivialAdditiveCharacter F}
  {ν : Correspondence.LocalAdditiveHaarMeasure F}

open scoped Classical in
/-- JPSS 1983, Proposition (8.1), at `s = 0` on unitary supercuspidal basis classes:
the pair L-polynomial of `a` and `b` has `1` as a root of multiplicity `1` if `a` is
the contragredient of `b` and `0` otherwise. Unequal ranks use (8.1)(i). Equal ranks
use (8.1)(ii) with the contragredient condition `π ⊗ α^{-u} ≃ σ̃` of Henniart 2002,
§3.3, printed p.598, in place of the printed `π ⊗ α^{-u} ≃ σ`. -/
theorem IsUnitaryBasisPairLPolynomial.rootMultiplicity_one
    (hν : Correspondence.IsSelfDualMeasure F ψ ν) {a b : UnitaryBasis.{uF, uV} F} {P : ℂ[X]}
    (h : IsUnitaryBasisPairLPolynomial F ψ ν a b P) :
    P.rootMultiplicity 1 = if a = unitaryContragredientBasisEquiv F b then 1 else 0 := by
  classical
  obtain ⟨⟨⟨_ | r, hr⟩, π⟩, ha⟩ := a
  · exact absurd hr (lt_irrefl 0)
  obtain ⟨⟨⟨_ | n, hn⟩, τ⟩, hb⟩ := b
  · exact absurd hn (lt_irrefl 0)
  induction π using Quotient.inductionOn with
  | h A =>
    induction τ using Quotient.inductionOn with
    | h B =>
      change IsPadicSymmetricLPolynomial F ψ ν A.obj.representation B.obj.representation P at h
      have hrank : ((⟨⟨⟨r + 1, hr⟩, ⟦A⟧⟩, ha⟩ : UnitaryBasis.{uF, uV} F) =
          unitaryContragredientBasisEquiv F ⟨⟨⟨n + 1, hn⟩, ⟦B⟧⟩, hb⟩) → r = n := by
        intro he
        have := congrArg (fun x : UnitaryBasis.{uF, uV} F => (x.val.1 : ℕ)) he
        simp only [unitaryContragredientBasisEquiv_rank] at this
        change r + 1 = n + 1 at this
        omega
      rcases lt_trichotomy n r with hlt | rfl | hgt
      · have h1 := supercuspidalUnequalRankLFactor.{uF, uV, uV} p F ψ ⟨ν, hν⟩ r n
          A.obj.representation B.obj.representation A.property.1 A.property.2
          (supercuspidalRep_isOfWhittakerType F ψ B) hlt
        simp only [IsPadicSymmetricLPolynomial, hlt.le, ↓reduceIte] at h
        rw [h.unique h1]
        split_ifs with he
        · exact absurd (hrank he) (by omega)
        · exact Polynomial.rootMultiplicity_eq_zero (by simp)
      · simp only [IsPadicSymmetricLPolynomial, le_refl, ↓reduceIte] at h
        have hpole := lPolynomialPoleOrderAtZero_of_supercuspidalEqualRank
          supercuspidalEqualRankLFactor.{uF, uV, uV} ⟨ν, hν⟩ A.property.1 A.property.2
          B.property.1 (supercuspidalRep_isOfWhittakerType F ψ B) h
        unfold lPolynomialPoleOrderAtZero contragredientIndicator at hpole
        rw [hpole]
        exact if_congr (mk_eq_unitaryContragredientBasisEquiv_iff A B ha hb).symm rfl rfl
      · have h1 := supercuspidalUnequalRankLFactor.{uF, uV, uV} p F ψ ⟨ν, hν⟩ n r
          B.obj.representation A.obj.representation B.property.1 B.property.2
          (supercuspidalRep_isOfWhittakerType F ψ A) hgt
        simp only [IsPadicSymmetricLPolynomial, Nat.not_le.mpr hgt, ↓reduceIte] at h
        rw [h.unique h1]
        split_ifs with he
        · exact absurd (hrank he) (by omega)
        · exact Polynomial.rootMultiplicity_eq_zero (by simp)

/-- The order at `X = 1` of the virtual pair L-factor `L(s, x × y)` is minus the
coefficient pairing of `x` with the contragredient of `y`. -/
theorem orderAtOneHom_unitaryPairLHom (hν : Correspondence.IsSelfDualMeasure F ψ ν)
    (x y : UnitaryLattice.{uF, uV} F) :
    orderAtOneHom (unitaryPairLHom F ψ ν x y) =
      -unitaryPairing F x (unitaryContragredientLatticeEquiv F y) := by
  classical
  let L₁ : UnitaryLattice.{uF, uV} F →ₗ[ℤ] UnitaryLattice.{uF, uV} F →ₗ[ℤ] ℤ :=
    (unitaryPairLHom F ψ ν).compr₂ orderAtOneHom.toIntLinearMap
  let L₂ : UnitaryLattice.{uF, uV} F →ₗ[ℤ] UnitaryLattice.{uF, uV} F →ₗ[ℤ] ℤ :=
    -((unitaryPairing F).compl₂ (unitaryContragredientLatticeEquiv F).toLinearMap)
  have hL : L₁ = L₂ := by
    refine integralBasis.ext fun a => integralBasis.ext fun b => ?_
    change orderAtOneHom (unitaryPairLHom F ψ ν (generator a) (generator b)) =
      -unitaryPairing F (generator a) (unitaryContragredientLatticeEquiv F (generator b))
    obtain ⟨P, hP⟩ := exists_isUnitaryBasisPairLPolynomial F ψ ν hν a b
    rw [unitaryPairLHom_generator, orderAtOneHom_apply, toMul_ofMul,
      coe_unitaryBasisPairLUnit hP, orderAtOneInt_inv_algebraMap hP.ne_zero,
      hP.rootMultiplicity_one hν, unitaryContragredientLatticeEquiv_generator]
    change _ = -pairing (generator a) (generator _)
    rw [pairing_generator_generator]
    split_ifs <;> simp
  exact LinearMap.congr_fun₂ hL x y

/-- If `1 / P` is the virtual pair L-factor of `x` and `y`, then the multiplicity of
the root `1` of `P` is the pairing of `x` with the contragredient of `y`. -/
theorem IsUnitaryPairLFactor.rootMultiplicity_one
    (hν : Correspondence.IsSelfDualMeasure F ψ ν) {x y : UnitaryLattice.{uF, uV} F}
    {P : ℂ[X]} (hP : P ≠ 0)
    (h : IsUnitaryPairLFactor F ψ ν x y (algebraMap ℂ[X] (RatFunc ℂ) P)⁻¹) :
    (P.rootMultiplicity 1 : ℤ) =
      unitaryPairing F x (unitaryContragredientLatticeEquiv F y) := by
  have h' := (isUnitaryPairLFactor_iff F ψ ν hν x y _).mp h
  have ho := orderAtOneHom_unitaryPairLHom hν x y
  rw [orderAtOneHom_apply, ← h', orderAtOneInt_inv_algebraMap hP] at ho
  omega

/-- The automorphic pole formula at `s = 0`. It uses JPSS 1983, (8.1), with the
equal-rank condition read with the contragredient as in Henniart 2002, §3.3, together
with (8.4), the product over pairs of blocks of two normalized parabolic inductions
from square-integrable representations. For
irreducible representations with unitary lattice supports `x` and `y`, the
multiplicity of the root `1` of their pair L-polynomial is the pairing of `x` with
the contragredient of `y`. -/
theorem rootMultiplicity_one_of_isLanglandsPairLPolynomial
    (hν : Correspondence.IsSelfDualMeasure F ψ ν) {r t : ℕ}
    (J : SmoothRep.{0, uF, uF} ℂ (GeneralLinear (r + 1) F.Carrier))
    (J' : SmoothRep.{0, uF, uF} ℂ (GeneralLinear (t + 1) F.Carrier))
    (hJ : J.IsIrreducible) (hJ' : J'.IsIrreducible)
    {x y : UnitaryLattice.{uF, uF} F}
    (hx : IsUnitaryLatticeSupport F J x) (hy : IsUnitaryLatticeSupport F J' y)
    {P : ℂ[X]} (hP : IsLanglandsPairLPolynomial.{uF, uF, uF} F ψ ν J J' P) :
    (P.rootMultiplicity 1 : ℤ) =
      unitaryPairing F x (unitaryContragredientLatticeEquiv F y) := by
  obtain ⟨B, σ, hσ, ⟨e⟩⟩ :=
    exists_equiv_unitarizableSupercuspidalProduct r.succ_pos hx
  obtain ⟨C, τ, hτ, ⟨e'⟩⟩ :=
    exists_equiv_unitarizableSupercuspidalProduct t.succ_pos hy
  have ht := Classification.isTempered_of_equiv_unitarizableSupercuspidalProduct
    F r.succ_pos B σ hσ J.representation e
  have ht' := Classification.isTempered_of_equiv_unitarizableSupercuspidalProduct
    F t.succ_pos C τ hτ J'.representation e'
  have hsym := RankinSelberg.IsLanglandsPairLPolynomial.symmetric_of_tempered hP hJ ht hJ' ht'
  exact (isUnitaryPairLFactor_of_equiv_productInduced ψ ν hν J J' hJ hJ' hx hy B σ hσ e
    C τ hτ e' hsym).rootMultiplicity_one hν hP.ne_zero

/-- The automorphic pole formula on classes of irreducible admissible objects. -/
theorem rootMultiplicity_one_of_isAutomorphicPairLPolynomial
    (hν : Correspondence.IsSelfDualMeasure F ψ ν) {r t : ℕ}
    (A : Correspondence.AutomorphicObject.{uF, uF} F r.succPNat)
    (A' : Correspondence.AutomorphicObject.{uF, uF} F t.succPNat)
    {x y : UnitaryLattice.{uF, uF} F}
    (hx : IsUnitaryLatticeSupport F A.obj x) (hy : IsUnitaryLatticeSupport F A'.obj y)
    {P : ℂ[X]}
    (hP : Correspondence.IsAutomorphicPairLPolynomial F ψ ν
      (Correspondence.automorphicClassOf F A) (Correspondence.automorphicClassOf F A') P) :
    (P.rootMultiplicity 1 : ℤ) =
      unitaryPairing F x (unitaryContragredientLatticeEquiv F y) := by
  have hL := (Correspondence.isAutomorphicPairLPolynomial_iff F A A' A.obj A'.obj
    (Representation.Equiv.refl _) (Representation.Equiv.refl _)).mp hP
  exact rootMultiplicity_one_of_isLanglandsPairLPolynomial hν A.obj A'.obj A.property.1
    A'.property.1 hx hy hL

end Langlands.VirtualRepresentation.PadicSupercuspidal
