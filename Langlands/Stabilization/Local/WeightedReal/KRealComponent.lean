import Langlands.Stabilization.Local.WeightedReal.KRealFull

/-! # Component extraction in the real full-Levi invariant pairing -/

noncomputable section

open Langlands Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped CategoryTheory.MonObj TensorProduct SimultaneousTransfer.PointInstances
  Transfer.Archimedean

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Local.WeightedReal

variable {K : MW.KSpace} (C : KOrbital.Data K) (i : K.family.Index)

/-- The span of the fibres over geometric semisimple classes intersected with one component. -/
def kComponentGeom := ⨆ s, (C i).geomOver (part (kFullClasses K s) i)

/-- Restriction of a full-Levi distribution to the component quotient. -/
def kComponentRestrict : kFullGeom C →ₗ[ℂ] kComponentGeom C i where
  toFun d := ⟨dual C d.val i, by
    refine Submodule.iSup_induction (fun s => geomOver C (kFullClasses K s))
      (motive := fun e => dual C e i ∈ kComponentGeom C i) d.property ?_ ?_ ?_
    · exact fun s e he => Submodule.mem_iSup_of_mem s ((mem_over C _ e).mp he i)
    · simp
    · intro e f he hf
      rw [map_add, Pi.add_apply]
      exact Submodule.add_mem _ he hf⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev kComponentTests := (C i).orbital.Q ⊗[ℂ] (C i).haar.Line
abbrev kComponentDists := kComponentGeom C i ⊗[ℂ] Module.Dual ℂ (C i).haar.Line

/-- Extension by zero transports a component measure back to the common line. -/
def kExtendTest : kComponentTests C i →ₗ[ℂ] KOrbital.I C ⊗[ℂ] Mes C :=
  TensorProduct.map (inject C i).toLinearMap (atComponent C i).symm.toLinearMap

/-- The distribution projection transports a dual measure by precomposition. -/
def kProjectDist : kFullGeom C ⊗[ℂ] DualMes C →ₗ[ℂ] kComponentDists C i :=
  TensorProduct.map (kComponentRestrict C i) (atComponent C i).symm.toLinearMap.dualMap

/-- Component coordinate taken in the measure used by the orbital integrals. -/
def kComponentTestCoord : kComponentTests C i ≃ₗ[ℂ] (C i).orbital.Q := by
  letI := (C i).affine
  letI := (C i).affineHom
  letI := (C i).finiteType
  exact HaarLine.testCoord (C i).D.dg (C i).orbital.Q

def kComponentDistCoord : kComponentDists C i ≃ₗ[ℂ] kComponentGeom C i := by
  letI := (C i).affine
  letI := (C i).affineHom
  letI := (C i).finiteType
  exact HaarLine.distCoord (C i).D.dg ↥(kComponentGeom C i)

/-- The full-Levi evaluation in the single component, with its own Haar line. -/
def kComponentInvariant : kComponentDists C i →ₗ[ℂ] Module.Dual ℂ (kComponentTests C i) := by
  letI := (C i).affine
  letI := (C i).affineHom
  letI := (C i).finiteType
  exact HaarLine.pairing (D := ↥(kComponentGeom C i)) (V := (C i).orbital.Q)
    (C i).D.dg ((C i).orbital.pairMap (kComponentGeom C i))

/-- Distributions decompose independently over the components. The fibre formula
ranges over the entire geometric class, including at singular semisimple points.
Values on extended tests recover precisely the separate component pairings. -/
def KRealComponentStatement : Prop :=
  ∀ (K : MW.KSpace) (C : KOrbital.Data K),
    Function.Bijective (fun d : kFullGeom C ⊗[ℂ] DualMes C => fun i => kProjectDist C i d) ∧
    ∀ i : K.family.Index,
      (∀ (s : {x : K.points // K.Semisimple x}) (d : geomOver C (kFullClasses K s) ⊗[ℂ] DualMes C),
        (kComponentDistCoord C i (kProjectDist C i (kGeomInclude C (kFullClasses K) s d))).val =
          (split C (kFullClasses K s) (distCoord C _ d) i).val) ∧
      ∀ f : kComponentTests C i,
        equiv C (testCoord C _ (kExtendTest C i f)) i = kComponentTestCoord C i f ∧
        (∀ j, j ≠ i → equiv C (testCoord C _ (kExtendTest C i f)) j = 0) ∧
        ∀ d : kFullGeom C ⊗[ℂ] DualMes C,
          kFullInvariant C d (kExtendTest C i f) = kComponentInvariant C i (kProjectDist C i d) f

#check KRealComponentStatement

end Langlands.Stabilization.Local.WeightedReal
