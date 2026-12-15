import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMRealParity
import Langlands.AbelianScheme.PolarizedFiniteLevel.RealActionPolarization
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMComparison

/-! # The real norm class of the CM away comparison -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open Langlands.CentralSimple Langlands.BaseChange.Unitary
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 300000
open Langlands.GroupScheme.SU3Root VirtualAway
open Langlands.Global.PrimeToFiniteAdeleCoordinates
open scoped NumberField
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)

variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
open KottwitzLocal HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "S" => D.similitudeSubfield t.rational
local notation "κ" => LocalResidueClosure v.1

namespace VirtualReference
variable (Z : VirtualReference C P v r hAway t.rational)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
variable (hD : D.IsDivision)
local notation "g" => (⟨(D.rationalInvolution.underlyingUnit t.rational : A),
  Algebra.self_mem_adjoin_singleton _ _⟩ : S)

open private VirtualForms.real_norm_iff VirtualForms.norm_real from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualCMRealParity

local notation "F" => D.similitudeSubfieldFixed t.rational hD

/-- An away frame whose real norm test has the parity of the chosen CM type. -/
def CMRealComparison (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (hD : D.IsDivision) (hell : IsElliptic D t.rational) :
    letI := D.finite
    letI := D.similitudeSubfieldField t.rational hD
    letI := D.similitudeSubfieldBaseAlgebra t.rational
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD t.rational hell
    CMType (S) → VirtualChange (D := D) t.rational → Prop := by
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational hell
  intro Ψ b
  exact Nonempty (RationalAwayFrame t Z compatibility b) ∧
    (b.EvenAt L ℝ 1 ↔ VirtualForms.RealParity (harrisCMSection E (algebraMap L K) τ₀) C.hodgeFunction Ψ)

include hD in
private theorem factor_real (I : RationalIdempotentImage (Z.diagonalEnd hD))
    (θ : ℂ ≃+* PadicAlgCl p) (hell : IsElliptic D t.rational) (a : Aˣ) :
    letI := D.finite
    letI := D.similitudeSubfieldField t.rational hD
    letI := D.similitudeSubfieldBaseAlgebra t.rational
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD t.rational hell
    ∀ (T : VirtualCMModel θ r g) [Algebra (ResidueField T.trait.R) κ]
      (e : Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ)) (H : CMTraceBasis (S))
      (c : VirtualChange (D := D) t.rational),
    let J := T.geometricPolarization κ P
    J.W.rationalPullback P Z.X.dualWitness (e.translated a.val) Z.X.polarization =
      comp0 _ _ _ (T.geometricAction κ c.val.val).asHom
        (J.W.cmAverage P (T.geometricAction κ) (homToHom0 J.lam) H) →
    c.EvenAt L ℝ 1 := by
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational hell
  intro T _ e H c J he
  have hconj (x : F) : IsCMField.complexConj (S) x.val = x.val := by
    let i : (S) →+* ℂ := Classical.choice inferInstance
    apply i.injective
    rw [IsCMField.complexEmbedding_complexConj, ← virtualReferenceConjugation D C hD t.rational hell,
      (mem_unitaryEmbeddingFixedField (D.similitudeSubfieldInvolution t.rational hD) x.val).mp x.property]
  let : IsTotallyReal (F) := by
    apply (isTotallyReal_iff_le_maximalRealSubfield (E := (F).toSubfield)).mpr
    intro x hx
    exact (IsCMField.complexConj_eq_self_iff (S) x).mp (hconj ⟨x, hx⟩)
  let : IsScalarTower E K (S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FiniteDimensional E (S) := Module.Finite.trans K _
  let : NumberField (F) := NumberField.of_module_finite E _
  let : IsAlgClosed κ := (placeClosedResidue_isAlgClosure v.1).1
  obtain ⟨ℓ, _, hℓ⟩ := Langlands.AbelianVariety.FrobeniusWeil.exists_prime_ne_zero κ
  rw [VirtualChange.evenAt_normUnit hD, VirtualForms.real_norm_iff]
  let z := VirtualChange.fixedUnit hD c
  change 0 < (Algebra.norm ℚ z.val : ℝ)
  rw [VirtualForms.norm_real]
  apply Finset.prod_pos
  intro τ _
  let ρ := (T.geometricAction κ).comp (algebraMap (F) (S))
  have hg : 0 < CM.degree T.Φ := by
    have h := T.Φ.two_mul_card
    have h' := Module.finrank_pos (R := ℚ) (M := ↥(S))
    unfold CM.degree
    omega
  refine J.W.positive_of_polarization_factor P Z.X.dualWitness ρ _ ℓ hℓ
    (T.geometric_dimension κ) hg (J.W.cmAverage_isRationalPolarization P
      (T.geometricAction κ) J.rational H) ?_ _ Z.X.isPolarization _ z.val z.ne_zero he τ
  intro x
  have hx := J.W.cmAverage_adjoint P (T.geometricAction κ) (homToHom0 J.lam) H x.val
  rw [hconj] at hx
  exact hx

omit [IsScalarTower ℚ K A] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] [Fact p.Prime] in
include hD in
private theorem remove_factor (b d : VirtualChange (D := D) t.rational) (c : S)
    (hd : d.val.val = c * b.val.val) (R : Prop) (hr : d.EvenAt L ℝ 1 ↔ R)
    (Q : (S) → Prop) (hq : Q c)
    (hp : ∀ w : VirtualChange (D := D) t.rational, Q w.val.val → w.EvenAt L ℝ 1) :
    ∃ w : VirtualChange (D := D) t.rational, Q w.val.val ∧ (b.EvenAt L ℝ 1 ↔ R) := by
  let z := VirtualChange.ratio hD d b
  have hz : z.val.val = c := by
    let := D.similitudeSubfieldField t.rational hD
    apply mul_right_cancel₀ b.val.ne_zero
    rw [← hd]
    exact Subtype.ext (VirtualChange.ratio_mul hD d b)
  have hq' : Q z.val.val := hz.symm ▸ hq
  exact ⟨z, hq', (VirtualChange.evenAt_iff_of_ratio hD L ℝ d b (hp z hq')).symm.trans hr⟩

set_option maxHeartbeats 190000 in
set_option maxRecDepth 2200 in
/-- For any fixed CM lift, isogeny and trace basis, one can keep the given
reference and realize the real parity test on the away change itself. -/
theorem exists_cmRealComparison (I : RationalIdempotentImage (Z.diagonalEnd hD))
    (θ : ℂ ≃+* PadicAlgCl p) (U : FrobeniusExtension.{0} p r)
    (ha : VirtualReferenceConditions (D := D) U t.rational) (he : Even (Module.finrank ℚ E * n))
    (a : Aˣ) (ha₀ : VirtualForms.diagonalFunctional D t.rational C a.val ≠ 0) :
    letI := D.finite
    letI := D.similitudeSubfieldField t.rational hD
    letI := D.similitudeSubfieldBaseAlgebra t.rational
    letI : NumberField (S) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD t.rational ha.2.1
    ∀ (T : VirtualCMModel θ r g) [Algebra (ResidueField T.trait.R) κ]
      (e : Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ)) (H : CMTraceBasis (S)),
    let J := T.geometricPolarization κ P
    ∃ b c : VirtualChange (D := D) t.rational, CMRealComparison t Z compatibility hD ha.2.1 T.Φ b ∧
      J.W.rationalPullback P Z.X.dualWitness (e.translated a.val) Z.X.polarization =
        comp0 _ _ _ (T.geometricAction κ c.val.val).asHom
          (J.W.cmAverage P (T.geometricAction κ) (homToHom0 J.lam) H) := by
  let := D.finite
  let := D.similitudeSubfieldField t.rational hD
  let := D.similitudeSubfieldBaseAlgebra t.rational
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD t.rational ha.2.1
  intro T _ e H J
  let u := Classical.choice complexExponentialStatement
  have hdata := exists_cmPeriodData t Z compatibility hD I θ U ha u a ha₀ T e H
  refine hdata.elim fun b h₁ => h₁.elim fun f h₂ => h₂.elim fun Ω h₃ => h₃.elim fun c hb => ?_
  have hr := VirtualForms.exists_realParity_change D t.rational C hD ha.2.2.1
    ha.2.1 (isCMSection_harrisCMSection E (algebraMap L K) τ₀) he L a ha₀ b (p := p) (θ := θ) (r := r) T u f Ω H c hb.2.1 hb.2.2.2
  refine hr.elim fun d hd => ?_
  let Q (x : S) := J.W.rationalPullback P Z.X.dualWitness (e.translated a.val) Z.X.polarization =
    comp0 _ _ _ (T.geometricAction κ x).asHom
      (J.W.cmAverage P (T.geometricAction κ) (homToHom0 J.lam) H)
  have hlast := remove_factor (L := L) t hD b d c hd.1 _ hd.2 Q hb.2.2.1
    (factor_real t Z hD I θ ha.2.1 a T e H)
  exact hlast.elim fun z hz => ⟨b, z, ⟨hb.1, hz.2⟩, hz.1⟩

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
