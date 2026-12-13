import Langlands.Representation.RealReductive.CasimirCoefficientCutoff
import Langlands.Representation.RealReductive.CasimirMultiplierTestPairing
import Langlands.Representation.RealReductive.KFiniteMultiplierStatement

/-! # The test multiplier in a representation with scalar Casimir -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} [MeasurableSpace G] [BorelSpace G]

section Top

variable [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (ν : Measure (⊤ : Subgroup G))

/-- The measure on the ambient group induced by integration over the full subgroup. -/
def measureFromTop : Measure G := Measure.map (Subtype.val : (⊤ : Subgroup G) → G) ν

theorem isHaarMeasure_measureFromTop [ν.IsHaarMeasure] : (measureFromTop ν).IsHaarMeasure :=
  (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).isHaarMeasure_map ν continuous_subtype_val
    (continuous_id.subtype_mk _)

omit [IsTopologicalGroup G] in
theorem integral_measureFromTop (f : G → ℂ) :
    (∫ g, f g ∂measureFromTop ν) = ∫ g : (⊤ : Subgroup G), f g ∂ν := by
  let e : (⊤ : Subgroup G) ≃ᵐ G :=
    ⟨Subgroup.topEquiv.toEquiv, continuous_subtype_val.measurable,
      (continuous_id.subtype_mk _).measurable⟩
  exact integral_map_equiv e f

omit [IsTopologicalGroup G] in
theorem dual_integratedOperator_eq_integral {V : HilbertRepresentation.{v, w} G}
    {f : G → ℂ} {T : V.Space →L[ℂ] V.Space} (hT : HasIntegratedOperator V.action ⊤ ν f T)
    (x : V.Space) (F : V.Space →L[ℂ] ℂ) :
    F (T x) = ∫ g, f g * F (V.action g x) ∂measureFromTop ν := by
  rw [integral_measureFromTop, (hT x).2, ← F.integral_comp_comm (hT x).1]
  simp only [map_smul, smul_eq_mul]

end Top

namespace CasimirForm

variable (B : R.CasimirForm) {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}

omit [MeasurableSpace G] [BorelSpace G] in
theorem cartanTube_mono {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) :
    R.cartanTube B r ⊆ R.cartanTube B t := fun g hg =>
  (B.mem_cartanTube_iff_cartanRadius_le g (hr.trans ht)).mpr
    (((B.mem_cartanTube_iff_cartanRadius_le g hr).mp hg).trans ht)

variable (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] [μ.IsInvInvariant]

theorem integral_casimirMultiplierTestAction_mul_coefficient (hY : B.IsAdaptedBasis Y s)
    {π : FrechetRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (hHC : IsHarishChandraModuleOf R π ρ dπ) (F : π.Space →L[ℂ] ℂ)
    (x : harishChandraSpace R π) {z : ℂ}
    (hz : UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) x = z • x)
    (α : CasimirMultiplier) (f : R.biKFiniteTestFunctions) :
    (∫ g, (B.casimirMultiplierTestAction μ α f : G → ℂ) g * F (π.action g x) ∂μ) =
      α.transform z * ∫ g, (f : G → ℂ) g * F (π.action g x) ∂μ := by
  obtain ⟨r, hr, hf⟩ := B.exists_cartanTube_contains_isCompact f.2.1.2.isCompact
  let t := r + (α.radius + 1)
  obtain ⟨q, U, -, hU, hq, he⟩ := exists_smoothTest_casimir_coefficient hHC F
    (Complex.conjCLE : ℂ →L[ℝ] ℂ) Y s x (z' := conj z) hz (fun a => map_mul (starRingEnd ℂ) z a)
    (B.isCompact_cartanTube t)
  have heq (p : R.biKFiniteTestFunctions) (hp : tsupport (p : G → ℂ) ⊆ R.cartanTube B t) :
      (∫ g, (p : G → ℂ) g * F (π.action g x) ∂μ) =
        ∫ g, (p : G → ℂ) g * conj ((q : G → ℂ) g) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    by_cases h : (p : G → ℂ) g = 0
    · rw [h, zero_mul, zero_mul]
    have h' : (q : G → ℂ) g = conj (F (π.action g x)) := hq (hU (hp (subset_tsupport _ h)))
    rw [h', starRingEnd_self_apply]
  rw [heq _ ((B.tsupport_casimirMultiplierTestAction_subset μ α f hr hf).trans
    (B.cartanTube_mono (add_nonneg hr α.radius_nonneg) (by unfold t; linarith))),
    heq f (hf.trans (B.cartanTube_mono hr (by unfold t; linarith [α.radius_nonneg])))]
  exact B.integral_casimirMultiplierTestAction_mul_of_local_casimir μ hY α hr f hf q z (he.mono hU)

variable [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (ν : Measure (⊤ : Subgroup G)) [Measure.IsHaarMeasure (measureFromTop ν)]
    [Measure.Regular (measureFromTop ν)] [Measure.IsMulRightInvariant (measureFromTop ν)]
    [Measure.IsInvInvariant (measureFromTop ν)]

/-- The integrated multiplier identity needs only the eigenvalue equation
for the vector to which the operators are applied. -/
theorem integrated_casimirMultiplierTestAction (hY : B.IsAdaptedBasis Y s)
    {V : HilbertRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)}
    (hHC : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
    (x : harishChandraSpace R V.toFrechet) {z : ℂ}
    (hz : UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) x = z • x)
    (α : CasimirMultiplier) (f : R.biKFiniteTestFunctions) {T T' : V.Space →L[ℂ] V.Space}
    (hT : HasIntegratedOperator V.action ⊤ ν f T)
    (hT' : HasIntegratedOperator V.action ⊤ ν (B.casimirMultiplierTestAction (measureFromTop ν) α f) T') :
    T' (x : V.toFrechet.Space) = α.transform z • T (x : V.toFrechet.Space) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun F => ?_
  rw [map_smul, smul_eq_mul]
  refine (dual_integratedOperator_eq_integral ν hT' (x : V.toFrechet.Space) F).trans ?_
  refine (B.integral_casimirMultiplierTestAction_mul_coefficient (measureFromTop ν) hY hHC F x hz α f).trans ?_
  exact congrArg (α.transform z * ·) (dual_integratedOperator_eq_integral ν hT (x : V.toFrechet.Space) F).symm

theorem integrated_casimirMultiplierTestAction_of_character (hY : B.IsAdaptedBasis Y s)
    (hΩ : R.casimir Y s ∈ R.envelopingCenter)
    {V : HilbertRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)}
    (hHC : IsHarishChandraModuleOf R V.toFrechet ρ dπ)
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ} (hχ : HasSpecifiedInfinitesimalCharacter R dπ χ)
    (α : CasimirMultiplier) (f : R.biKFiniteTestFunctions) {T T' : V.Space →L[ℂ] V.Space}
    (hT : HasIntegratedOperator V.action ⊤ ν f T)
    (hT' : HasIntegratedOperator V.action ⊤ ν (B.casimirMultiplierTestAction (measureFromTop ν) α f) T')
    (x : harishChandraSpace R V.toFrechet) :
    T' (x : V.toFrechet.Space) =
      α.transform (χ ⟨R.casimir Y s, hΩ⟩) • T (x : V.toFrechet.Space) := by
  exact B.integrated_casimirMultiplierTestAction ν hY hHC x
    (DFunLike.congr_fun (hχ ⟨R.casimir Y s, hΩ⟩) x) α f hT hT'

end CasimirForm
end Langlands.RealReductive.RealReductiveGroup
