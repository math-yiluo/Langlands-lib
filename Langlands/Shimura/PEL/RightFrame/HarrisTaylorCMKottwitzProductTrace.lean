import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCompactTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFiniteTest
import Langlands.Global.AdelicGroupPolish

/-! # The trace of the split Hecke test on the Harris quotient -/

noncomputable section

set_option autoImplicit false

open NumberField MeasureTheory
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal
open LevelHecke KottwitzUnramified

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
    [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

set_option hygiene false in
local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "H" => KottwitzGlobal.QuotientPoints D.rationalInvolution
set_option hygiene false in
local notation "Λ" => KottwitzGlobal.rationalSubgroup D.rationalInvolution
set_option hygiene false in
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints

variable (hD : D.IsDivision) (hG : IsConnectedReductive D.rationalGroupScheme)
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (fInf : TestFunction σ χ)
    {R : Type*} [CommRing R] (ι : R →+* ℂ) (J : CompactOpenLevel Gf)
    (w : Gf ⧸ J.subgroup →₀ R)
    {μ₁ : Measure (normOne σ)} {μH : Measure H}
    (hμ : IsProductHaar σ μ₁ J.subgroup μH)

set_option maxHeartbeats 600000 in
/-- The operator trace of the compact quotient test for the specified product Haar measure. -/
def kottwitzProductTrace : ℂ := by
  let e := (D.kottwitzNormOneEquiv hD hG).toHomeomorph
  let : T2Space H := e.symm.isEmbedding.t2Space
  let : LocallyCompactSpace H := e.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology H := e.symm.secondCountableTopology
  let : DiscreteTopology Λ := D.kottwitzRationalSubgroup_discrete hD hG
  let : μH.IsHaarMeasure := hμ.isHaarMeasure
  let : μH.IsMulRightInvariant := hμ.isMulRightInvariant
  exact operatorTrace (quotientIntegratedAction σ μH (rationalQuotientMeasure σ μH)
    (rationalQuotientMeasure_isCompatible σ μH)
    (compactQuotientTest σ χ J.subgroup ι J.openSubgroup.isOpen J.isCompact fInf w))

set_option maxHeartbeats 650000 in
/-- The compatible geometric package gives the same trace as the compact quotient action. -/
theorem geometricValue_eq_kottwitzProductTrace
    (S : GeometricSide σ μH fInf.toFun (fun y => ι (w y))) :
    S.value = D.kottwitzProductTrace hD hG fInf ι J w hμ := by
  let e := (D.kottwitzNormOneEquiv hD hG).toHomeomorph
  let : T2Space H := e.symm.isEmbedding.t2Space
  let : LocallyCompactSpace H := e.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology H := e.symm.secondCountableTopology
  let : DiscreteTopology Λ := D.kottwitzRationalSubgroup_discrete hD hG
  let : CompactSpace (LeftQuotient Λ) := D.kottwitzQuotient_compact hD hG
  let : μH.IsHaarMeasure := hμ.isHaarMeasure
  let : μH.IsMulRightInvariant := hμ.isMulRightInvariant
  exact D.geometricValue_eq_compactQuotientTrace μH (rationalQuotientMeasure σ μH)
    (rationalQuotientMeasure_isCompatible σ μH) hG fInf ι J.openSubgroup J.isCompact w S

variable {p₀ : ℕ} [Fact p₀.Prime]
    {Lp : Subgroup ((σ).Points (FiniteCompletion ℚ (rationalPrimePlace p₀)))}
    {Kaway : Subgroup ((σ).PrimeToPoints p₀)}
    (hsplit : J.subgroup.map ((σ).finiteAdelicPointsSplit p₀
      (Fact.out : p₀.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap ((σ).dividingLocalMap p₀
        ⟨rationalPrimePlace p₀, natCast_mem_rationalPrimePlace p₀⟩).toMonoidHom).prod Kaway)

set_option maxHeartbeats 650000 in
/-- The split finite test in the geometric sum is the coefficient function of the
finite Hecke product used in the operator trace. -/
theorem geometricValue_eq_kottwitzSplitHeckeTrace
    {B : Type*} [Field B] [CharZero B] (j : B →+* ℂ)
    {m : ℕ} (packet : Fin m → TestFunction σ χ)
    (b : LevelHeckeAlgebra B J.subgroup) (f : LevelHeckeAlgebra ℚ Lp)
    (S : GeometricSide σ μH (packetAverage D packet)
      (heckeConvolution j b (splitLocalTest σ p₀ Kaway f))) :
    S.value = D.kottwitzProductTrace hD hG (averageTestFunction σ packet) j J
      (b * splitLocalHeckeElement hsplit f : LevelHeckeAlgebra B J.subgroup).1 hμ := by
  let a := splitLocalHeckeElement (R := B) hsplit f
  have hlocal : splitLocalTest σ p₀ Kaway f =
      fun y : Gf => j (a.1 (y : Gf ⧸ J.subgroup)) :=
    funext (splitLocalTest_eq_splitLocalHeckeElement hsplit j f)
  have hφ : heckeConvolution j b (splitLocalTest σ p₀ Kaway f) =
      fun y : Gf => j ((b * splitLocalHeckeElement hsplit f : LevelHeckeAlgebra B J.subgroup).1
        (y : Gf ⧸ J.subgroup)) :=
    (congrArg (heckeConvolution j b) hlocal).trans (funext (heckeConvolution_levelHecke j b a))
  have hf : packetAverage D packet = (averageTestFunction σ packet).toFun := rfl
  revert S
  rw [hφ, hf]
  exact D.geometricValue_eq_kottwitzProductTrace hD hG (averageTestFunction σ packet) j J _ hμ

end Langlands.Shimura.CentralSimpleUnitaryData
