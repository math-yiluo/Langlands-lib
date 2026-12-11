import Langlands.Representation.RealReductive.InducedCompactPictureFiberTrace
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionProof
import Langlands.Representation.RealReductive.LeviClassRepresentativesProof
import Langlands.Representation.RealReductive.ParabolicLeviConjugationFibres
import Langlands.Representation.RealReductive.FullSliceRegularCharacter

/-! # The induced character distribution for finite-dimensional inducing data -/

noncomputable section

open Function Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace Manifold Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

/-- On a full slice with trivial split Lie component, the regular character of a
finite-dimensional representation equals its pointwise operator trace. -/
theorem fullSliceCharacter_eq_operatorTrace (R : RealReductiveGroup A G)
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {π : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ π.Space]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (g : R.zeroGroup) (hg : R.IsRegular (g : G)) :
    Θ g = operatorTrace (π.action (g : G)) := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).secondCountableTopology
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let : m.IsHaarMeasure := e.isHaarMeasure_map μ
  let D : G → ℂ := Θ ∘ e.symm
  let tr : G → ℂ := fun x => operatorTrace (π.action x)
  have hD : LocallyIntegrable D m := R.locallyIntegrable_fullSliceCharacter h₀ hs hΘ
  have htr : Continuous tr := π.continuous_operatorTrace_action
  have htest (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) :
      (∫ x, (f : G → ℂ) x * D x ∂m) = ∫ x, (f : G → ℂ) x * tr x ∂m := by
    have hf := (R.mem_testFunction_of_fullSlice h₀ hs (χ := χ)).mpr
      ⟨f.contMDiff, f.hasCompactSupport⟩
    obtain ⟨T, _, ht, hI⟩ := hΘ.2.2 f hf
    have hmapD := e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
      (fun x => (f : G → ℂ) x * D x)
    change (∫ x, (f : G → ℂ) x * D x ∂m) =
      ∫ x : R.zeroGroup, (f : G → ℂ) (e x) * Θ (e.symm (e x)) ∂μ at hmapD
    simp only [e.symm_apply_apply] at hmapD
    change (∫ x, (f : G → ℂ) x * D x ∂m) =
      ∫ x : R.zeroGroup, (f : G → ℂ) (x : G) * Θ x ∂μ at hmapD
    rw [hmapD, ← ht]
    have hmapTr := e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
      (fun x => (f : G → ℂ) x * tr x)
    change (∫ x, (f : G → ℂ) x * tr x ∂m) =
      ∫ x : R.zeroGroup, (f : G → ℂ) (x : G) * operatorTrace (π.action (x : G)) ∂μ at hmapTr
    rw [hmapTr]
    let b := stdOrthonormalBasis ℂ π.Space
    simp_rw [operatorTrace_eq_sum_diagonal b, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hI (b i)).2]
      simpa only [innerSL_apply_apply, inner_smul_right] using
        ((innerSL ℂ (b i)).integral_comp_comm (hI (b i)).1).symm
    · intro i _
      simpa only [Function.comp_apply, innerSL_apply_apply, inner_smul_right] using
        (innerSL ℂ (b i)).integrable_comp (hI (b i)).1
  have hae : D =ᵐ[m] tr := by
    apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, R.lieAlgebra) hD htr.locallyIntegrable
    intro f hf hcompact
    let fℂ : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G :=
      ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf,
        hcompact.comp_left Complex.ofReal_zero⟩
    simpa only [fℂ, Complex.real_smul, Pi.smul_apply, smul_eq_mul] using htest fℂ
  have hc : ContinuousOn D R.regularSet :=
    hΘ.1.comp e.symm.continuous.continuousOn (fun x hx => hx)
  have heq : D (e g) = tr (e g) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) R.isOpen_regularSet
      hc htr.continuousOn hg
  change Θ (e.symm (e g)) = operatorTrace (π.action (g : G)) at heq
  simpa only [e.symm_apply_apply] using heq

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "L" => P.leviSlice
local notation "N" => P.nilradicalSubgroup
local notation "Q" => ConjugationQuotient P.leviSliceRange

/-- Sum of the Levi quotient weights on the fibre above an ambient regular element. -/
def leviConjugationFiberSum (a : L → ℂ) (ha : ∀ l z : L, a (l * z * l⁻¹) = a z)
    (w : R.zeroGroup → ℂ) : R.zeroGroup → ℂ :=
  restrictedFiberSum P.leviConjugation P.leviConjugationRegularSet
    (P.leviConjugationIntegrand a ha w)

/-- At a strongly regular element the quotient weights sum to the test function times the
induced character, provided each inducing term has the Levi square-root discriminant factor. -/
theorem leviConjugationFiberSum_eq_inducedCharacter (hR : R.IsConnectedRealPoints)
    {g : R.zeroGroup} (hg : R.IsStronglyRegular g)
    (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual)
    (hconj : ∀ x y : P.leviSubgroup,
      P.inducingCharacterTerm Θδ ν (y * x * y⁻¹) = P.inducingCharacterTerm Θδ ν x)
    (a : L → ℂ) (ha : ∀ l z : L, a (l * z * l⁻¹) = a z)
    (hterm : ∀ z : L, let l : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
      P.leviGroup.IsRegular l →
      P.inducingCharacterTerm Θδ ν l = (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) * a z)
    (w : R.zeroGroup → ℂ) :
    P.leviConjugationFiberSum a ha w g = w g * P.inducedCharacter Θδ ν g := by
  classical
  obtain ⟨s, hs⟩ := leviClassRepresentatives R hR P g hg.1
  let e := P.leviConjugationFiberEquiv hR hg hs
  let e' : {q : Q // P.leviConjugation q = g} ≃
      {q : P.leviConjugationRegularSet // P.leviConjugation q = g} :=
    { toFun := fun q => ⟨⟨q.1, by
        change R.IsRegular (P.leviConjugation q.1 : G)
        rw [q.2]
        exact hg.1⟩, q.2⟩
      invFun := fun q => ⟨q.1.1, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [leviConjugationFiberSum, restrictedFiberSum_eq_sum _ _ _ _ (e.trans e'),
    P.inducedCharacter_eq Θδ ν hconj hg.1 hs, ← mul_assoc, Finset.mul_sum]
  rw [Finset.univ_eq_attach, ← Finset.sum_attach s
    (fun r => w g * ((Real.sqrt |R.weylDiscriminant (g : G)| : ℂ))⁻¹ *
      P.inducingCharacterTerm Θδ ν r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  change P.leviConjugationIntegrand a ha w (e r : Q) =
    w g * ((Real.sqrt |R.weylDiscriminant (g : G)| : ℂ))⁻¹ *
      P.inducingCharacterTerm Θδ ν r.1
  obtain ⟨x, z, hz, hzq⟩ := P.leviConjugationFiberEquiv_apply hR hg hs r
  let l : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
  have hl : l = r.1 := Subtype.ext hz
  have hD : R.weylDiscriminant (l : G) = R.weylDiscriminant (g : G) := by
    obtain ⟨y, hy⟩ := hs.1 r.1 r.2
    rw [hl, hy]
    exact R.weylDiscriminant_conj hR (y : G) (g : G)
  have hDl : P.leviGroup.IsRegular l := by
    intro hzero
    have hp := P.abs_weylDiscriminant_levi hR l
    rw [hD, hzero, abs_zero, mul_zero] at hp
    exact hg.1 (abs_eq_zero.mp hp)
  have hDlC : (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hDl)).ne'
  have hDgC : (Real.sqrt |R.weylDiscriminant (g : G)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hg.1)).ne'
  have hdisc :
      (Real.sqrt |R.weylDiscriminant (g : G)| : ℂ) =
        ((P.nilradicalLangJacobian l * Real.exp (P.rho (P.splitCoord l)) : ℝ) : ℂ) *
          (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) := by
    rw [← Complex.ofReal_mul, ← hD, P.sqrt_abs_weylDiscriminant_levi hR]
  have hden : ((P.nilradicalLangJacobian l * Real.exp (P.rho (P.splitCoord l)) : ℝ) : ℂ) ≠ 0 :=
    (mul_ne_zero_iff.mp (hdisc ▸ hDgC)).1
  have hq : P.leviConjugation (e r : Q) = g := (e r).2
  change (e r : Q) = _ at hzq
  rw [hzq] at hq
  rw [hzq, P.leviConjugationIntegrand_mk a ha w (connectedRealPointsInnerType A G R hR),
    hq, ← hl, hterm z hDl, hdisc]
  change w g * a z / ((P.nilradicalLangJacobian l * Real.exp (P.rho (P.splitCoord l)) : ℝ) : ℂ) = _
  field_simp [hden, hDlC]
  rfl

/-- The induced class function represents the integrated trace for finite-dimensional
unitary inducing data. -/
theorem inducedCharacterDistribution_of_finiteDimensional
    (hR : R.IsConnectedRealPoints) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    [FiniteDimensional ℂ δ.Space] (ν : P.ComplexDual) (hδ : δ.IsUnitary)
    {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θδ : P.zeroLevi.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χM μM Θδ)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μL : Measure L) (μN : Measure N) [μL.IsHaarMeasure] [μN.IsHaarMeasure]
    {χ : R.splitComponent →* ℂˣ} (f : TestFunction R χ) :
    Integrable (fun g : R.zeroGroup => f.val (g : G) * P.inducedCharacter Θδ ν g) μ ∧
      HasTraceOn (P.normalizedInduction δ ν).action R.zeroGroup μ f
        (∫ g : R.zeroGroup, f.val (g : G) * P.inducedCharacter Θδ ν g ∂μ) := by
  let a := P.finiteDimensionalInducingClassFunction δ ν
  let ha := P.finiteDimensionalInducingClassFunction_conj δ ν
  let w : R.zeroGroup → ℂ := fun g => f.val (g : G)
  let F := P.leviConjugationFiberSum a ha w
  have hterm (z : L) : let l : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
      P.leviGroup.IsRegular l →
      P.inducingCharacterTerm Θδ ν l = (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) * a z := by
    let l : P.leviSubgroup := ⟨(z : R.zeroGroup), z.property⟩
    change P.leviGroup.IsRegular l → _
    intro hl
    let : MeasurableSpace P.zeroLeviSubgroup := borel _
    let : BorelSpace P.zeroLeviSubgroup := ⟨rfl⟩
    have hmem : P.zeroLeviPart l ∈ P.zeroLevi.zeroGroup :=
      P.zeroLevi_zeroGroup_eq_top ▸ Subgroup.mem_top _
    have htr := P.zeroLevi.fullSliceCharacter_eq_operatorTrace P.zeroLevi_zeroGroup_eq_top
      P.zeroLevi_lieSplitComponent_eq_bot hΘ ⟨P.zeroLeviPart l, hmem⟩
      ((P.leviGroup_isRegular_iff l).mp hl)
    classical
    change (Real.sqrt |P.leviGroup.weylDiscriminant l| : ℂ) *
      (if hm : P.zeroLeviPart l ∈ P.zeroLevi.zeroGroup then Θδ ⟨P.zeroLeviPart l, hm⟩ else 0) *
      Complex.exp (ν (P.splitCoord l)) = _
    rw [dite_eq_left hmem, htr]
    change _ = _ * (Complex.exp (ν (P.splitCoord l)) * operatorTrace (δ.action (P.zeroLeviPart l)))
    ring
  have hconj := inducingCharacterTermInvariance R hR P δ μM inferInstance χM Θδ hΘ ν
  have heq : F =ᵐ[μ] fun g => w g * P.inducedCharacter Θδ ν g :=
    (R.ae_isStronglyRegular_zeroGroup hR μ).mono fun _ hg =>
      P.leviConjugationFiberSum_eq_inducedCharacter hR hg Θδ ν hconj a ha hterm w
  obtain ⟨hi, ht⟩ := P.hasTraceOn_leviConjugationFiberSum δ ν hR hδ μ μL μN f
  exact ⟨hi.congr heq, integral_congr_ae heq ▸ ht⟩

end ParabolicPair

end Langlands.RealReductive
