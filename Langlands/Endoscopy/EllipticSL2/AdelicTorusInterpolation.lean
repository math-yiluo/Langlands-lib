import Langlands.Endoscopy.EllipticSL2.OrbitInterpolation
import Langlands.Stabilization.Elliptic.SL2.MeasuresCancellation
import Langlands.GroupScheme.GaloisPointRational

/-! # Continuous interpolation of rational torus values in the adeles -/

noncomputable section
open MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Elliptic Langlands.Stabilization.Elliptic.SL2
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.EllipticSL2.AdelicTorus
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Discrete
variable {X I Γ : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace Γ] [DiscreteTopology Γ]

/-- Point evaluations at distinct points of a closed discrete subspace are
orbital integrals on singletons. -/
private theorem point_orbits {e : Γ → X} (he : Topology.IsClosedEmbedding e)
    {p : I → Γ} (hp : Function.Injective p) :
    ClosedOrbits (fun i (_ : Unit) => e (p i)) (fun _ => Measure.dirac ()) := by
  refine ⟨fun i => continuous_const.isClosedEmbedding (fun _ _ _ => Subsingleton.elim _ _),
    fun _ _ _ _ h => hp (he.injective h), ?_, ?_, fun _ => inferInstance⟩
  · intro x
    obtain ⟨C, hc, hx⟩ := exists_compact_mem_nhds x
    refine ⟨C, hx, ((he.isCompact_preimage hc).finite_of_discrete.preimage hp.injOn).subset ?_⟩
    rintro i ⟨_, ⟨_, rfl⟩, hi⟩
    exact hi
  · intro i
    refine ⟨fun U _ h => ?_⟩
    obtain ⟨x, hx⟩ := h
    cases x
    simp [Measure.dirac_apply_of_mem hx]

end Discrete

variable {K : Type} [Field K] [NumberField K] {p : ∀ E : Quadratics K, Presentation E}

local instance affine (E : Quadratics K) :
    _root_.AlgebraicGeometry.IsAffine (schemeTorus (p E).d).toGrp.X.left := by
  have := (isConnectedReductive_torus (p := p) E).isAffineHom
  infer_instance

local instance finiteType (E : Quadratics K) :
    _root_.AlgebraicGeometry.LocallyOfFiniteType (schemeTorus (p E).d).toGrp.X.hom := by
  have := (isConnectedReductive_torus (p := p) E).smooth
  infer_instance

/-- The diagonal point evaluated by `SL2.torusValue`. -/
def principal (p : ∀ E : Quadratics K, Presentation E) (E : Quadratics K)
    (z : RegularPoints (p E).d) : AdelicGroupPoints K (schemeTorus (p E).d).toGrp :=
  extendSection K (schemeTorus (p E).d).toGrp (Adeles K) ((rationalTorusEquiv (p E).d).symm z.val)

open _root_.CategoryTheory _root_.AlgebraicGeometry in
private theorem principal_eq (E : Quadratics K) (z : RegularPoints (p E).d) :
    principal p E z = rational K (schemeTorus (p E).d).toGrp
      (rationalCoeffEquiv K _ ((rationalTorusEquiv (p E).d).symm z.val)) := by
  apply Over.OverMorphism.ext
  let x := (rationalTorusEquiv (p E).d).symm z.val
  change _ = Spec.map (CommRingCat.ofHom (algebraMap K (Adeles K))) ≫
    (rationalCoeffEquiv K (schemeTorus (p E).d).toGrp x).left
  rw [rationalCoeffEquiv_left]
  rfl

theorem closedOrbits (p : ∀ E : Quadratics K, Presentation E) (E : Quadratics K) :
    ClosedOrbits (fun z (_ : Unit) => principal p E z) (fun _ => Measure.dirac ()) := by
  let H := (schemeTorus (p E).d).toGrp
  let q : RegularPoints (p E).d → rationalSubgroup K H := fun z =>
    ⟨principal p E z, _, (principal_eq E z).symm⟩
  have hq : Function.Injective q := by
    intro z w h
    have he : principal p E z = principal p E w := congrArg Subtype.val h
    rw [principal_eq, principal_eq] at he
    exact Subtype.ext ((rationalTorusEquiv _).symm.injective
      ((rationalCoeffEquiv K H).injective (rational_injective K H he)))
  exact point_orbits (Γ := ↥(rationalSubgroup K H)) (p := q) (e := Subtype.val)
    (rationalSubgroup_isClosed K H).isClosedEmbedding_subtypeVal hq

/-- Interpolate the regular rational values on one adelic norm-one torus. -/
theorem exists_test_iff (E : Quadratics K) (w : RegularPoints (p E).d → ℂ) :
    (∃ h : AdelicGroupPoints K (schemeTorus (p E).d).toGrp → ℂ, Continuous h ∧
      HasCompactSupport h ∧ ∀ z, h (principal p E z) = w z) ↔
    (Function.support w).Finite := by
  simpa using (closedOrbits p E).exists_test_iff isOpen_univ w

/-- Continuity and compact support on each torus separately. -/
def Tests (h : TorusFunctions p) : Prop :=
  ∀ E, Continuous (h E) ∧ HasCompactSupport (h E)

theorem exists_tests_iff (w : ∀ E, RegularPoints (p E).d → ℂ) :
    (∃ h : TorusFunctions p, Tests h ∧ ∀ E z, torusValue h E z = w E z) ↔
    ∀ E, (Function.support (w E)).Finite := by
  constructor
  · rintro ⟨h, hc, he⟩ E
    exact (exists_test_iff E (w E)).mp ⟨h E, (hc E).1, (hc E).2, he E⟩
  · intro hw
    choose h hc hs he using fun E => (exists_test_iff (p := p) E (w E)).mpr (hw E)
    exact ⟨h, fun E => ⟨hc E, hs E⟩, he⟩

end Langlands.Endoscopy.EllipticSL2.AdelicTorus
