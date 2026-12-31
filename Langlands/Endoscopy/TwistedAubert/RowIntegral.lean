import Langlands.Endoscopy.TwistedAubert.RowMeasure
import Langlands.Representation.NormalizedIntertwining.InversionIntegralCoordinates
import Langlands.Representation.Plancherel.StandardIntertwiningMeasure

/-! # Weak integration of a whole orbit in block coordinates -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.RowAssignment
open GeneralLinear Geometric NormalizedIntertwining QuotientIntegration
open MeasureTheory HarmonicAnalysis Induction
open scoped NNReal
universe u v

private theorem scaled_simple {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    {G : Type*} [Group G] [TopologicalSpace G]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (L : W →ₗ[ℂ] V) {μ : Measure X} {ν : Measure Q}
    {p : X → Q} (hp : Measurable p) {a : ℝ≥0} (ha : a ≠ 0)
    (hm : ν = a • Measure.map p μ) (s : SimpleFunc Q W) (hs : s.FinMeasSupp ν) :
    SmoothWeakIntegral.HasIntegral ρ μ (fun z => L (s (p z)))
      ((((a⁻¹ : ℝ≥0) : ℝ) : ℂ) • L (AlgebraicIntegral.integral ν s)) := by
  have h := SmoothWeakIntegral.hasIntegral_simpleFunc (ρ := ρ) (s.map L) (hs.map L.map_zero)
  rw [AlgebraicIntegral.integral_linearMap s hs L] at h
  have hm' : a⁻¹ • ν = Measure.map p μ := by rw [hm,inv_smul_smul₀ ha]
  have h' := h.smul_measure_nnreal a⁻¹
  rw [hm'] at h'
  intro ℓ
  obtain ⟨hi,he⟩ := h' ℓ
  exact ⟨(integrable_map_measure hi.aestronglyMeasurable hp.aemeasurable).mp hi,
    (integral_map hp.aemeasurable hi.aestronglyMeasurable).symm.trans he⟩

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {n : ℕ} {B C : BlockShape n} (x : RowAssignment B C) (D : x.OrbitData T)
local notation "W" => x.cell.val.val
local notation "Q" => QuotientIntegration.LeftQuotient (parabolicOrbitNestedIntersection F.Carrier B C W)

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- For a whole cell the source quotient and the transported nested
coinvariants recover the original coefficient. -/
def orbitProjection :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ A : SmoothRep.{0,u,v} ℂ (B.Levi F.Carrier),
      Representation.Coinvariants (parabolicOrbitNestedCoefficient F.Carrier B C W
        (T.leviHalfModulus B) A.representation) →ₗ[ℂ] A := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro A
  let e := T.parabolicOrbitNormalizedNestedCoefficientEquiv B C x.cell.val D.S D.R
    D.source D.target A.representation
  let j := CuspidalSupport.fullRefinedJacquetEquiv T B D.S (x.source_full D.S D.source.2.1)
    A.representation
  exact j.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.toLinearMap

theorem orbitProjection_mk :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (A : SmoothRep.{0,u,v} ℂ (B.Levi F.Carrier)) (z : A),
      x.orbitProjection D A (Representation.Coinvariants.mk
        (parabolicOrbitNestedCoefficient F.Carrier B C W (T.leviHalfModulus B)
          A.representation) z) = z := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  intro A z
  let j := CuspidalSupport.fullRefinedJacquetEquiv T B D.S (x.source_full D.S D.source.2.1)
    A.representation
  exact congrArg j.toLinearEquiv (T.parabolicOrbitNormalizedNestedCoefficientEquiv_mk
    B C x.cell.val D.S D.R D.source D.target A.representation z)

private theorem compact_modulus (T : F.TopologicalData) (l : maximalCompactLevi T C) :
    Jacquet.inverseHalfCharacter (T.leviModulus C) l.val = 1 := by
  apply (Jacquet.inverseHalfCharacter_eq_one _ _).mpr
  rw [T.leviModulus_apply]
  have hm (i : Fin C.length) : T.determinantNorm (C.size i) (l.val i) = 1 :=
    determinantNorm_eq_one_of_mem_integralSubgroup _ (l.prop i (Set.mem_univ _))
  simp only [hm, one_pow, div_one, Finset.prod_const_one]

/-- One scalar, independent of the representation, orbit section, and compact
Levi element, accounts for the choice of compatible measures. -/
theorem orbitValue_integral [MeasurableSpace F.Carrier] (μ : Measure F.Carrier) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [BorelSpace F.Carrier] [μ.IsAddHaarMeasure],
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (A : SmoothRep.{0,u,v} ℂ (B.Levi F.Carrier))
      (g : CompactFunctions (parabolicOrbitStabilizer F.Carrier B C W)
        (parabolicOrbitCoefficient F.Carrier B C W (T.leviHalfModulus B) A.representation))
      (l : maximalCompactLevi T C),
      SmoothWeakIntegral.HasIntegral A.representation
        (Measure.pi fun _ : InversionCoordinates B x.order => μ)
        (fun z => eval _ _ g.val ((x.kernelPoint F.Carrier z).val.val *
          C.leviInParabolic F.Carrier l.val)) (c • x.orbitValue D A g l.val) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.secondCountableTopology
  let := T.generalLinearLocallyCompactSpace n
  intro _ _
  let _ : MeasurableSpace Q := borel _
  have _ : BorelSpace Q := ⟨rfl⟩
  have _ := D.measures.quotientFinite
  obtain ⟨a,ha,hm⟩ := x.quotient_eq F.Carrier D.measures μ
  refine ⟨(((a⁻¹ : ℝ≥0) : ℝ) : ℂ),by exact_mod_cast inv_ne_zero ha,?_⟩
  intro A g l
  let f := T.parabolicOrbitIntegralIntegrand B C W A g l.val
  have hs : f.FinMeasSupp D.measures.quotient :=
    quotientCoinvariantSimple_finMeasSupp _ _ D.measures.quotient
      (T.parabolicOrbitIntegralKernelSlice B C W A g l.val)
  have h := scaled_simple A.representation (x.orbitProjection D A)
    (x.continuous_quotientPoint F.Carrier).measurable ha hm f hs
  have hv : x.orbitValue D A g l.val = x.orbitProjection D A
      (AlgebraicIntegral.integral D.measures.quotient f) := by
    unfold orbitValue
    rw [compact_modulus T l, Units.val_one, one_smul]
    rfl
  have he (z : InversionCoordinates B x.order → F.Carrier) :
      x.orbitProjection D A (f (x.quotientPoint F.Carrier z)) =
        eval _ _ g.val ((x.kernelPoint F.Carrier z).val.val * C.leviInParabolic F.Carrier l.val) := by
    exact x.orbitProjection_mk D A _
  rw [hv, ← funext he]
  exact h

end Langlands.Endoscopy.TwistedAubert.RowAssignment
