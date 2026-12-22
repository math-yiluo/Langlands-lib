import Langlands.Endoscopy.GeometricTransfer.ArchLocalization
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Orbital quotients of a finite union of archimedean components -/

noncomputable section
open Set Filter Topology
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital

open SimultaneousTransfer

universe u v w
variable {ι : Type} (A : ι → ArchOrbital.{u,v,w}) (m : HaarFrame.{u})

/-- Tests in the common measure coordinate with evaluations indexed by the
 disjoint union of the component regular sets. -/
def familyTests : Tests.{u,v} where
  Test := ∀ i, (A i).tests.Test
  haar := m
  Index := Σ i, (A i).tests.Index
  orbital p := ((A p.1).tests.orbital p.2).comp (LinearMap.proj p.1)

/-- Product topology on tests and disjoint union topology on points. -/
def family : ArchOrbital.{u,v,w} where
  tests := familyTests A m
  topology := inferInstanceAs (TopologicalSpace (∀ i, (A i).tests.Test))
  addGroup := inferInstanceAs (IsTopologicalAddGroup (∀ i, (A i).tests.Test))
  smul := inferInstanceAs (ContinuousSMul ℂ (∀ i, (A i).tests.Test))
  X := Σ i, (A i).X
  value := {
    toFun := fun f p => (A p.1).value (f p.1) p.2
    map_add' := by
      intro f g
      funext p
      exact congrFun (map_add (A p.1).value (f p.1) (g p.1)) p.2
    map_smul' := by
      intro c f
      funext p
      exact congrFun (map_smul (A p.1).value c (f p.1)) p.2 }

namespace Family

theorem kernel (f : ∀ i, (A i).tests.Test) :
    f ∈ (family A m).tests.kernel ↔ ∀ i, f i ∈ (A i).tests.kernel := by
  have aux (B : ArchOrbital.{u,v,w}) (g : B.tests.Test) :
      g ∈ B.tests.kernel ↔ ∀ j, B.tests.orbital j g = 0 := by
    simp only [Tests.kernel, Submodule.mem_iInf, LinearMap.mem_ker]
  refine (aux (family A m) f).trans ?_
  exact ⟨fun h i => (aux (A i) _).mpr fun j => h ⟨i, j⟩,
    fun h j => (aux (A j.1) _).mp (h j.1) j.2⟩

def split : (family A m).Q →ₗ[ℂ] (∀ i, (A i).Q) := by
  refine (family A m).tests.kernel.liftQ
    (LinearMap.pi fun i => (A i).tests.classOf.comp (LinearMap.proj i)) ?_
  intro f hf
  apply LinearMap.mem_ker.mpr
  funext i
  change (A i).tests.classOf (f i) = 0
  apply LinearMap.mem_ker.mp
  rw [(A i).tests.ker_classOf]
  exact (kernel A m f).mp hf i

theorem split_proj (f : ∀ i, (A i).tests.Test) (i : ι) :
    split A m ((family A m).proj f) i = (A i).proj (f i) := rfl

theorem split_bijective : Function.Bijective (split A m) := by
  constructor
  · intro x y he
    obtain ⟨f, rfl⟩ := (family A m).proj_surjective x
    obtain ⟨g, rfl⟩ := (family A m).proj_surjective y
    apply (orbitalQuotient (family A m).tests).2
    intro j
    exact congrArg ((A j.1).tests.eval j.2) (congrFun he j.1)
  · intro x
    choose f hf using fun i => (A i).proj_surjective (x i)
    exact ⟨(family A m).proj f, funext hf⟩

private theorem component_quotient : IsQuotientMap (Pi.map fun i => (A i).proj) :=
  (IsOpenQuotientMap.piMap (f := fun i => (A i).proj) fun i =>
    ⟨(A i).proj_surjective, (A i).proj.continuous, (A i).proj_open⟩).isQuotientMap

/-- The topology on the quotient is exactly the product of the quotient topologies. -/
def equiv : (family A m).Q ≃L[ℂ] (∀ i, (A i).Q) where
  __ := LinearEquiv.ofBijective (split A m) (split_bijective A m)
  continuous_toFun := by
    apply ((family A m).continuous_iff _).mpr
    exact (component_quotient A).continuous
  continuous_invFun := by
    let e := LinearEquiv.ofBijective (split A m) (split_bijective A m)
    apply (component_quotient A).continuous_iff.mpr
    have h : e.symm ∘ (Pi.map fun i => (A i).proj) = fun f => (family A m).proj f := by
      funext f
      exact e.symm_apply_apply ((family A m).proj f)
    change Continuous (e.symm ∘ (Pi.map fun i => (A i).proj))
    rw [h]
    exact (family A m).proj.continuous

theorem equiv_proj (f : ∀ i, (A i).tests.Test) (i : ι) :
    equiv A m ((family A m).proj f) i = (A i).proj (f i) := rfl

theorem eval (x : (family A m).Q) (i : ι) (j : (A i).tests.Index) :
    (family A m).tests.eval ⟨i, j⟩ x = (A i).tests.eval j (equiv A m x i) := by
  obtain ⟨f, rfl⟩ := (family A m).proj_surjective x
  rfl

/-- Vanishing on a neighbourhood can be checked on each open component. -/
theorem away (S : Set (Σ i, (A i).X)) (f : ∀ i, (A i).tests.Test) :
    f ∈ (family A m).away S ↔ ∀ i, f i ∈ (A i).away ((Sigma.mk (β := fun i => (A i).X) i) ⁻¹' S) := by
  have he (i : ι) : (Sigma.mk (β := fun i => (A i).X) i) ⁻¹' tsupport ((family A m).value f) =
      tsupport ((A i).value (f i)) := by
    unfold tsupport
    exact isOpenMap_sigmaMk.preimage_closure_eq_closure_preimage continuous_sigmaMk _
  constructor
  · intro hf i
    change Disjoint _ _ at hf
    change Disjoint (tsupport ((A i).value (f i))) _
    rw [← he]
    exact Disjoint.preimage _ hf
  · intro hf
    apply Set.disjoint_left.mpr
    rintro ⟨i, x⟩ hx hS
    have h : x ∈ tsupport ((A i).value (f i)) := by rw [← he]; exact hx
    exact Set.disjoint_left.mp (hf i) h hS

end Family
end Langlands.Endoscopy.GeometricTransfer.ArchOrbital
