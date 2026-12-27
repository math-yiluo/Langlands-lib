import Langlands.Endoscopy.GeometricTransfer.ArchCuspidalPartition
import Langlands.Endoscopy.GeometricTransfer.ArchInduction
import Langlands.Endoscopy.GeometricTransfer.ChamberCuspidal

/-! # Cuspidality from regular restriction formulas and common elliptic expansions -/

noncomputable section
open Set Filter Topology TopologicalSpace
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital
universe u v w a
variable {A B : ArchOrbital.{u,u,u}} {P : Type v} [TopologicalSpace P]
  {Q : Type w} [TopologicalSpace Q] {p : Parameter A P} {q : Parameter B Q}

namespace Restriction
variable (R : Restriction p q)

/-- The ambient indices read by nonzero scalar multiples on regular lower rows. -/
def indices : Set A.tests.Index := {i | ∃ j ∈ R.regular, ∃ c : ℂ, c ≠ 0 ∧
  ∀ x, B.tests.eval j (R.map x) = c * A.tests.eval i x}

theorem eq_zero_iff (x : A.Q) : R.map x = 0 ↔ ∀ i ∈ R.indices, A.tests.eval i x = 0 := by
  constructor
  · rintro hx i ⟨j, _, c, hc, he⟩
    have h := he x
    rw [hx, map_zero, eq_comm] at h
    exact (mul_eq_zero.mp h).resolve_left hc
  intro hx
  have hreg (j) (hj : j ∈ R.regular) : B.tests.eval j (R.map x) = 0 := by
    obtain ⟨i, _, c, he⟩ := R.eval j hj
    rw [he]
    by_cases hc : c = 0
    · rw [hc, zero_mul]
    · rw [hx i ⟨j, hj, c, hc, he⟩, mul_zero]
  have hall (j) : B.tests.eval j (R.map x) = 0 := by
    have h := R.detects _ (Set.finite_singleton (q.index j)) (R.map x)
      (Eventually.of_forall hreg)
    obtain ⟨V, hV, hs⟩ := mem_comap.mp h
    exact hs (show q.index j ∈ V from mem_of_mem_nhds
      (mem_nhdsSet_iff_forall.mp hV _ (mem_singleton _)))
  obtain ⟨f, hf⟩ := B.proj_surjective (R.map x)
  rw [← hf, ← map_zero B.proj]
  apply (B.tests.classOf_eq_iff f 0).mpr
  intro j
  rw [map_zero]
  rw [← hf] at hall
  exact hall j

end Restriction

/-- A family of proper restrictions out of one orbital quotient. -/
structure ProperRestrictions (p : Parameter A P) where
  J : Type a
  lower : J → ArchOrbital.{u,u,u}
  param : J → Type w
  [top : ∀ j, TopologicalSpace (param j)]
  q : ∀ j, Parameter (lower j) (param j)
  restriction : ∀ j, Restriction p (q j)

namespace ProperRestrictions
attribute [local instance] top
variable (R : ProperRestrictions.{u,v,w,a} p)

abbrev map (j : R.J) := (R.restriction j).map

def cusp : Submodule ℂ A.Q := ⨅ j, LinearMap.ker (R.map j).toLinearMap

theorem rows (x : A.Q) : x ∈ R.cusp ↔
    ∀ i ∈ ⋃ j, (R.restriction j).indices, A.tests.eval i x = 0 := by
  rw [cusp, Submodule.mem_iInf]
  constructor
  · intro h i hi
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    exact ((R.restriction j).eq_zero_iff x).mp (h j) i hj
  · exact fun h j => ((R.restriction j).eq_zero_iff x).mpr fun i hi => h i (mem_iUnion.mpr ⟨j, hi⟩)

theorem definedByRows : DefinedByRows A R.cusp := ⟨_, R.rows⟩

variable (Y : ∀ j, Set (R.param j))

abbrev support (j : R.J) : Set (R.lower j).X := (R.q j).point ⁻¹' Y j

def localCusp : Submodule ℂ A.Q :=
  ⨅ j, ((R.lower j).germKernel (R.support Y j)).comap (R.map j).toLinearMap

theorem mem_localCusp (x : A.Q) : x ∈ R.localCusp Y ↔
    ∀ j, (R.lower j).localize (R.support Y j) (R.map j x) = 0 := by
  rw [localCusp, Submodule.mem_iInf]
  apply forall_congr'
  intro j
  change R.map j x ∈ (R.lower j).germKernel (R.support Y j) ↔ _
  exact (Submodule.Quotient.mk_eq_zero _).symm

theorem cusp_le : R.cusp ≤ R.localCusp Y := by
  intro x hx
  apply (R.mem_localCusp Y x).mpr
  intro j
  have h : R.map j x = 0 := (Submodule.mem_iInf _).mp hx j
  rw [h, map_zero]

theorem kernel_le {X : Set P} (hX : X.Finite) (hY : ∀ j, (Y j).Finite)
    (up : ∀ j, MapsTo (R.restriction j).up (Y j) X) :
    A.germKernel (p.point ⁻¹' X) ≤ R.localCusp Y :=
  le_iInf fun j => (R.restriction j).kernel hX (hY j) (up j)

open Chamber
variable {D : Type} {charts : D → A.Chamber} (B : EllipticFamily charts)

/-- Every remaining ray can be read from a bounded finite combination of lower
regular rows tending to their assigned supports. -/
def LowerRays : Prop := ∀ d z, (∀ i, (B.piece i).weight d z = 0) →
  Nonempty (Ray.Inversion (R.support Y) R.map ((charts d).ray z))

theorem flatOutside (rays : R.LowerRays Y B) {x : A.Q} (hx : x ∈ R.localCusp Y) :
    B.FlatOutside x := by
  intro d z hz
  obtain ⟨M⟩ := rays d z hz
  exact M.flat x ((R.mem_localCusp Y x).mp hx)

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {r : A.tests.Index → ι → F} {k : ι → ℕ}
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [T1Space E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [FirstCountableTopology E] [CompleteSpace E] {stage : E →L[ℂ] A.Q}
  [Finite D] [∀ d, FiniteDimensional ℝ (charts d).E]

/-- Compare the global and local definitions for the given family of proper
restrictions. The chamber gluing hypothesis concerns just the Taylor expansions. -/
theorem localized {X : Set P} (hX : X.Finite) (hY : ∀ j, (Y j).Finite)
    (up : ∀ j, MapsTo (R.restriction j).up (Y j) X)
    (atlas : Atlas charts stage r k) (H : A.SmoothParameter (p.point ⁻¹' X) r)
    (cont : ∀ i ∈ ⋃ j, (R.restriction j).indices, Continuous (A.tests.eval i ∘ stage))
    (rays : R.LowerRays Y B)
    (jump : ∀ x, B.FlatOutside x → ∀ i, (B.piece i).Common x)
    (lifts : ∀ i, (B.piece i).PolynomialLifts R.cusp) :
    R.cusp ⊔ A.germKernel (p.point ⁻¹' X) = R.localCusp Y := by
  have h {x : A.Q} (hx : x ∈ R.localCusp Y) := R.flatOutside Y B rays hx
  exact B.localized atlas H (MultiplierSubspace.of_rows _ R.rows cont) lifts _
    (R.cusp_le Y) (R.kernel_le Y hX hY up) (fun x hx => jump x (h hx)) (fun _ hx => h hx)

end ProperRestrictions
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
