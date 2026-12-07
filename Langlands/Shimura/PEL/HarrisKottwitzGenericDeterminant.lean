import Langlands.Shimura.PEL.HarrisKottwitzGenericFibre
import Langlands.Shimura.PEL.HarrisTaylorCMGeneratorDeterminant
import Langlands.Shimura.PEL.HarrisTaylorCMFullAlgebraDeterminant

/-! # The order-basis test on the generic fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped BigOperators nonZeroDivisors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Langlands.AbelianScheme Langlands.PrimeLocalIntegers
open Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {S : Scheme.{0}} (s : S ⟶ Spec (.of K)) (B : AbelianScheme S)
    (i : Dat.order →ₐ[PrimeLocalIntegers p] EndP p B) (ρ : A →ₐ[ℚ] End0 B)

local notation "sCM" => s ≫ cmConjugationBaseMap E K
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L K) τ₀
local notation "basisFamily" => (fun k : Fin Dat.rank => (Dat.basis k : A))

omit [IsCMField K] in
private theorem fullAlgebraConditionAt_of_basis
    {U : S.Opens} {I : Type} [Fintype I]
    (e : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B.Lie.over U)
    (V : Over U)
    (h : D.HarrisTaylorCMFullAlgebraLieDeterminantConditionAt C sCM B ρ e basisFamily V)
    {ι : Type} [Fintype ι] (a : ι → A) :
    D.HarrisTaylorCMFullAlgebraLieDeterminantConditionAt C sCM B ρ e a V := by
  classical
  let c (k : ι) (j : Fin Dat.rank) := Dat.ratBasis.repr (a k) j
  choose m hm using fun k =>
    IsLocalization.exist_integer_multiples_of_finite (ℤ⁰) (c k)
  choose r hr using hm
  have ha (k : ι) : (m k : ℤ) • a k = ∑ j, r k j • (Dat.basis j : A) := by
    rw [← Dat.ratBasis.sum_repr (a k), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (↑(m k) : ℤ) • (c k j • Dat.ratBasis j) = r k j • (Dat.basis j : A)
    rw [← smul_assoc (m k : ℤ) (c k j) (Dat.ratBasis j), ← hr k j,
      Dat.ratBasis_apply]
    exact Int.cast_smul_eq_zsmul ℚ (r k j) (Dat.basis j : A)
  have hs : D.HarrisTaylorCMFullAlgebraLieDeterminantConditionAt C sCM B ρ e
      (fun k => (m k : ℤ) • a k) V := by
    unfold HarrisTaylorCMFullAlgebraLieDeterminantConditionAt at h ⊢
    rw [funext ha, lieRationalSectionDeterminant_sum_zsmul_family,
      D.kottwitzReflexDeterminantBaseChange_sum_zsmul_family,
      HodgeDeterminant.map_linearVariables, h]
    simp only [map_intCast]
  unfold HarrisTaylorCMFullAlgebraLieDeterminantConditionAt at hs ⊢
  rw [lieRationalSectionDeterminant_zsmul_family,
    D.kottwitzReflexDeterminantBaseChange_zsmul_family,
    HodgeDeterminant.map_rescaleVariables] at hs
  simp only [map_intCast] at hs
  apply HodgeDeterminant.rescaleVariables_injective
    (fun k => ((m k : ℤ) : Γ(S, V.left))) _ hs
  intro k
  have hmK : ((m k : ℤ) : K) ≠ 0 := by
    exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp (m k).property)
  simpa only [map_intCast] using
    (isUnit_iff_ne_zero.mpr hmK).map (secHom sCM V.left).hom

/-- On the generic base the polynomial test on the order basis is equivalent to the
normalized reflex-field test on all rational Lie charts and families. -/
theorem genericDeterminantCondition_iff
    (hρ : ∀ b : Dat.order, ρ (b : A) = endPToEnd0 p B (i b)) :
    Dat.DeterminantCondition (s ≫ primeLocalGenericMap K p) B i ↔
      D.HarrisRationalLieDeterminantCondition C hΦ
        (D.harrisTaylorReflexStructure C sCM) B ρ := by
  rw [← D.harrisTaylorCMFullAlgebraLieDeterminantCondition_iff_reflex C sCM B ρ]
  have haction :
      (endPToEnd0 p B).comp i.toRingHom = ρ.toRingHom.comp Dat.order.val.toRingHom := by
    ext b : 1
    exact (hρ b).symm
  have hbasis (U : S.Opens) (I : Type) [Fintype I]
      (e : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B.Lie.over U)
      (V : Over U) :
      liePSectionDeterminant p
          (HarrisKottwitzPrimeLocalDatum.baseScalars (s ≫ primeLocalGenericMap K p)) B
          i.toRingHom e (fun k => Dat.basis k) V =
        Dat.sectionDeterminant (s ≫ primeLocalGenericMap K p) V.left ↔
      D.HarrisTaylorCMFullAlgebraLieDeterminantConditionAt C sCM B ρ e basisFamily V := by
    unfold HarrisTaylorCMFullAlgebraLieDeterminantConditionAt
    rw [liePSectionDeterminant_eq_rational _ _ sCM, haction,
      genericSectionDeterminant_eq_rational Dat s V.left,
      D.secHom_harrisTaylorReflexStructure C sCM]
    simp only [kottwitzReflexDeterminantBaseChange, MvPolynomial.map_map]
    rfl
  constructor
  · intro h ι _ a U I _ e V
    exact fullAlgebraConditionAt_of_basis Dat s B ρ e V ((hbasis U I e V).mp (h U I e V)) a
  · intro h U I _ e V
    exact (hbasis U I e V).mpr (h _ basisFamily U I e V)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
