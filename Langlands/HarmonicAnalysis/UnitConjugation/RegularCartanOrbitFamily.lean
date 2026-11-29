import Langlands.HarmonicAnalysis.UnitConjugation.CartanOrbitalMajorant
import Langlands.HarmonicAnalysis.UnitConjugation.CompatibleOrbitalMeasures
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerStructure
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleOrbitalConvergence

/-! # Regular orbital integrals on a fixed Cartan quotient -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory QuotientIntegration Set

universe u v

section Algebra

variable (F : Type u) [Field F] [CharZero F] {A : Type v} [Ring A] [Algebra F A]
  [FiniteDimensional F A] [IsSemisimpleRing A]

/-- A regular point of a commutative centralizer has the same associative centralizer. -/
theorem regularCentralizer_eq_of_mem_cartan {x : A}
    (hC : ∀ y z : Subalgebra.centralizer F ({x} : Set A), y * z = z * y)
    (y : Subalgebra.centralizer F ({x} : Set A)) (hy : (y : A) ∈ regularSet F A) :
    Subalgebra.centralizer F ({(y : A)} : Set A) = Subalgebra.centralizer F ({x} : Set A) := by
  let C := Subalgebra.centralizer F ({x} : Set A)
  let D := Subalgebra.centralizer F ({(y : A)} : Set A)
  have hD := (regularCentralizerStructure F A (y : A) hy).2.1
  apply le_antisymm
  · change D.toSubmodule ≤ C.toSubmodule
    rw [← hD, Submodule.span_le]
    rintro _ ⟨z, hz, n, rfl⟩
    exact C.mul_mem (Subalgebra.center_le_centralizer F _ hz) (C.pow_mem y.property n)
  · intro z hz
    exact (IdempotentCentralizer.mem_centralizer_singleton_iff F).mpr
      (congrArg Subtype.val (hC y ⟨z, hz⟩))

/-- The stabilizer is constant on the regular points of the fixed Cartan. -/
theorem regularStabilizer_eq_of_mem_cartan [TopologicalSpace A] [IsTopologicalRing A] {x : A}
    (hC : ∀ y z : Subalgebra.centralizer F ({x} : Set A), y * z = z * y)
    (y : Subalgebra.centralizer F ({x} : Set A)) (hy : (y : A) ∈ regularSet F A) :
    conjugationCentralizer (y : A) = conjugationCentralizer x := by
  ext g
  rw [← unit_mem_associativeCentralizer_iff (F := F) (y : A),
    ← unit_mem_associativeCentralizer_iff (F := F) x,
    regularCentralizer_eq_of_mem_cartan F hC y hy]

end Algebra

section Convergence

variable (F : Type u) [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
  [T1Space F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [IsModuleTopology F A]

include F in
omit [CharZero F] [IsSemisimpleRing A] [T2Space A] in
/-- Integrability on a closed orbit, presented using any equal stabilizer subgroup. -/
theorem integrable_comp_orbitPoint_of_isClosed_orbit (y : A) {H : Subgroup Aˣ}
    (hH : H = conjugationCentralizer y)
    (hy : IsClosed (conjugationSaturation ({y} : Set A)))
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (ν : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts ν]
    (p : LeftQuotient H → A)
    (hp : ∀ g : Aˣ, p (leftQuotientMap H g) = conjugationHomeomorph g⁻¹ y)
    (f : SchwartzBruhat A) : Integrable (f ∘ p) ν := by
  subst H
  have heq : (f : A → ℂ) ∘ p = orbitalIntegrand y f := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rw [comp_apply, ← leftQuotientMap_apply, hp]; rfl
  rw [heq]
  exact orbitalIntegralConverges_of_isClosed_orbit F y hy ν f

/-- A fixed compatible Cartan quotient integrates every test at every regular Cartan point. -/
theorem integrable_cartanOrbitalPoint {x : A} (hx : x ∈ regularSet F A)
    (hC : ∀ y z : Subalgebra.centralizer F ({x} : Set A), y * z = z * y)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (ν : Measure (LeftQuotient (conjugationCentralizer x))) [IsFiniteMeasureOnCompacts ν]
    (y : Subalgebra.centralizer F ({x} : Set A)) (hy : (y : A) ∈ regularSet F A)
    (f : SchwartzBruhat A) : Integrable (fun q => f (cartanOrbitalPoint F x hC (q, y))) ν := by
  let : IsReduced (Subalgebra.centralizer F ({x} : Set A)) :=
    (regularCentralizerStructure F A x hx).2.2.2
  obtain ⟨p, hp, hpY⟩ := exists_separable_aeval_of_mem_reduced_subalgebra F _ y
  exact integrable_comp_orbitPoint_of_isClosed_orbit F (y : A)
    (regularStabilizer_eq_of_mem_cartan F hC y hy).symm
    (isClosed_conjugationSaturation_of_separable (A := A) F hp hpY) ν
    (fun q => cartanOrbitalPoint F x hC (q, y)) (fun _ => rfl) f

end Convergence

end Langlands.HarmonicAnalysis.UnitConjugation
