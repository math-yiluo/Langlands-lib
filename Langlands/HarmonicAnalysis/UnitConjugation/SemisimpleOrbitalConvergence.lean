import Langlands.HarmonicAnalysis.UnitConjugation.ConjugacyOrbitTopology
import Langlands.HarmonicAnalysis.UnitConjugation.SeparableRootOrbit
import Mathlib.FieldTheory.Perfect
import Mathlib.Topology.Algebra.Polynomial

/-! # Convergence on semisimple conjugacy orbits -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory QuotientIntegration Set Polynomial

universe u v

variable (F : Type*) [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T1Space F]
  {A : Type*} [Ring A] [Algebra F A] [FiniteDimensional F A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A] [T2Space A]

/-- The orbit of an element annihilated by a separable polynomial is closed. -/
theorem isClosed_conjugationSaturation_of_separable {x : A} {p : F[X]}
    (hp : p.Separable) (hx : aeval x p = 0) : IsClosed (conjugationSaturation ({x} : Set A)) := by
  let : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
  let Z := {y : A | aeval y p = 0}
  let O := conjugationSaturation ({x} : Set A)
  have hZ : IsClosed Z := isClosed_eq p.continuous_aeval continuous_const
  have hUnits : IsOpen {a : A | IsUnit a} :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)).isOpen_range
  have hO : IsClosed ((Subtype.val : Z → A) ⁻¹' O) :=
    (separableRootOrbitClopen F A hUnits p hp x hx).1
  have hOZ : O ⊆ Z := by
    intro y hy
    obtain ⟨g, v, hv, rfl⟩ := mem_conjugationSaturation_iff.mp hy
    rw [mem_singleton_iff] at hv
    subst v
    let j : A →ₐ[F] A :=
      { toFun := conjugationHomeomorph g
        map_one' := by simp
        map_mul' a b := by simp [mul_assoc]
        map_zero' := by simp
        map_add' a b := by simp [mul_add, add_mul]
        commutes' t := by
          change (g : A) * algebraMap F A t * (g⁻¹ : Aˣ).val = algebraMap F A t
          rw [← Algebra.commutes t (g : A), mul_assoc, g.mul_inv, mul_one] }
    change aeval (j x) p = 0
    rw [aeval_algHom_apply, hx, map_zero]
  have heq : Subtype.val '' ((Subtype.val : Z → A) ⁻¹' O) = O := by
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun hy => ⟨⟨y, hOZ hy⟩, hy, rfl⟩⟩
  change IsClosed O
  rw [← heq]
  exact hZ.isClosedMap_subtype_val _ hO

omit [TopologicalSpace F] [IsTopologicalDivisionRing F] [T1Space F]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A] [T2Space A] in
/-- An element of a finite-dimensional reduced subalgebra over a perfect field has a
separable annihilating polynomial. -/
theorem exists_separable_aeval_of_mem_reduced_subalgebra [PerfectField F]
    (C : Subalgebra F A) [IsReduced C] (x : C) : ∃ p : F[X], p.Separable ∧ aeval (x : A) p = 0 := by
  let p := minpoly F x
  refine ⟨p, PerfectField.separable_iff_squarefree.mpr
    ((minpoly.isRadical F x).squarefree (minpoly.ne_zero_of_finite F x)), ?_⟩
  change aeval (C.val x) p = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

include F in
omit [T2Space A] in
/-- Orbital integrals of all Schwartz–Bruhat tests converge on a closed conjugacy orbit
with any quotient measure finite on compact sets. -/
theorem orbitalIntegralConverges_of_isClosed_orbit (x : A)
    (hx : IsClosed (conjugationSaturation ({x} : Set A)))
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (ν : Measure (LeftQuotient (conjugationCentralizer x))) [IsFiniteMeasureOnCompacts ν] :
    OrbitalIntegralConverges x ν := by
  intro f
  let e := conjugationOrbitHomeomorph F x
  let j : LeftQuotient (conjugationCentralizer x) → A := fun q => (e q : A)
  have hj : Topology.IsClosedEmbedding j := hx.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding
  have hf : orbitalIntegrand x f = (f : A → ℂ) ∘ j := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  rw [hf]
  exact (f.continuous.comp hj.continuous).integrable_of_hasCompactSupport
    (f.hasCompactSupport.comp_isClosedEmbedding hj)

/-- Over a perfect field, the convergent orbital integrals of elements of reduced
subalgebras include all tests for every quotient measure finite on compact sets. -/
def SemisimpleOrbitalConvergenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [PerfectField F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T1Space F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A] [T2Space A],
    ∀ (C : Subalgebra F A) [IsReduced C] (x : C),
      ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer (x : A)))]
        [BorelSpace (LeftQuotient (conjugationCentralizer (x : A)))]
        (ν : Measure (LeftQuotient (conjugationCentralizer (x : A)))) [IsFiniteMeasureOnCompacts ν],
        OrbitalIntegralConverges (x : A) ν

theorem semisimpleOrbitalConvergence : SemisimpleOrbitalConvergenceStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ C _ x _ _ ν _
  obtain ⟨p, hp, hx⟩ := exists_separable_aeval_of_mem_reduced_subalgebra F C x
  exact orbitalIntegralConverges_of_isClosed_orbit F (x : A)
    (isClosed_conjugationSaturation_of_separable (A := A) F hp hx) ν

end Langlands.HarmonicAnalysis.UnitConjugation
