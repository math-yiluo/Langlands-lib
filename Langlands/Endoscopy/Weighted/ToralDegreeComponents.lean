import Langlands.Endoscopy.Weighted.ToralMonodromyDegree
import Langlands.Endoscopy.LocalDuality.ComponentsProof

/-! # Degree-zero characters and components of the fixed dual torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralMonodromy
open Nonstandard CentralProjection LocalDuality Multiplicative

variable {D : BasedDatum} {G : Type*} [Group G] (m : G →* D.datum.Aut)

/-- The component of a monodromy-fixed dual point in the complex topology. -/
def fixedComponent : (originalSystem D m).fixed →* Components (LocalDuality.cocharacterAction m) where
  toFun κ := component _ ⟨κ.val, (mem_fixed_iff m _).mp κ.property⟩
  map_one' := map_one (component (LocalDuality.cocharacterAction m))
  map_mul' κ η := map_mul (component (LocalDuality.cocharacterAction m))
    ⟨κ.val, (mem_fixed_iff m _).mp κ.property⟩ ⟨η.val, (mem_fixed_iff m _).mp η.property⟩

theorem fixedComponent_surjective : Function.Surjective (fixedComponent m) := by
  intro z
  obtain ⟨κ, rfl⟩ := QuotientGroup.mk'_surjective _ z
  exact ⟨⟨κ.val, (mem_fixed_iff m _).mpr κ.property⟩, rfl⟩

theorem finite_components : Finite (Components (LocalDuality.cocharacterAction m)) :=
  (componentDuality (LocalDuality.cocharacterAction m)).2.1

variable {P : Submodule ℤ (Classes m)} (hP : P = Submodule.torsion ℤ (Classes m))

include hP in
private theorem exists_dualityOn :
    ∃ e : Components (LocalDuality.cocharacterAction m) ≃* (Multiplicative P →* ℂˣ),
      ∀ (κ : (originalSystem D m).fixed) (x : P),
        e (fixedComponent m κ) (ofAdd x) = (characterEquiv m).symm κ (ofAdd x.val) := by
  subst P
  obtain ⟨e, he⟩ := (componentDuality (LocalDuality.cocharacterAction m)).2.2
  refine ⟨e, fun κ x => ?_⟩
  exact DFunLike.congr_fun (he ⟨κ.val, (mem_fixed_iff m _).mp κ.property⟩) (ofAdd x)

/-- Component duality for any presentation of the torsion subgroup as a submodule. -/
def dualityOn : Components (LocalDuality.cocharacterAction m) ≃* (Multiplicative P →* ℂˣ) :=
  (exists_dualityOn m hP).choose

theorem dualityOn_apply (κ : (originalSystem D m).fixed) (x : P) :
    dualityOn m hP (fixedComponent m κ) (ofAdd x) = (characterEquiv m).symm κ (ofAdd x.val) :=
  (exists_dualityOn m hP).choose_spec κ x

/-- Characters of the kernel of integral degree are exactly fixed dual components. -/
def degreeDuality : Components (LocalDuality.cocharacterAction m) ≃*
    (Multiplicative (LinearMap.ker (degree m)) →* ℂˣ) :=
  dualityOn m (ker_degree m)

theorem degreeDuality_project (κ : (originalSystem D m).fixed) (y : D.Y)
    (hy : degree m (project m y) = 0) :
    degreeDuality m (fixedComponent m κ) (ofAdd ⟨project m y, hy⟩) = κ.val (ofAdd y) :=
  dualityOn_apply m (ker_degree m) κ ⟨project m y, hy⟩

include hP in
theorem fixedComponent_eq_iff (κ η : (originalSystem D m).fixed) :
    fixedComponent m κ = fixedComponent m η ↔
      ∀ y : D.Y, project m y ∈ P → κ.val (ofAdd y) = η.val (ofAdd y) := by
  rw [← (dualityOn m hP).injective.eq_iff]
  constructor
  · intro h y hy
    have he := DFunLike.congr_fun h (ofAdd ⟨project m y, hy⟩)
    rw [dualityOn_apply, dualityOn_apply] at he
    exact he
  · intro h
    apply MonoidHom.ext
    intro x
    change dualityOn m hP _ (ofAdd x.toAdd) = dualityOn m hP _ (ofAdd x.toAdd)
    rw [dualityOn_apply, dualityOn_apply]
    obtain ⟨y, hy⟩ := project_surjective m x.toAdd.val
    rw [← hy]
    exact h y (hy.symm ▸ x.toAdd.property)

end Langlands.Endoscopy.Weighted.ToralMonodromy
