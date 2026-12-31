import Langlands.Stabilization.Local.WeightedReal.KRealComponent

/-! # Restriction, extension by zero and cancellation of Haar coordinates -/

noncomputable section

open Langlands Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped CategoryTheory.MonObj TensorProduct SimultaneousTransfer.PointInstances
  Transfer.Archimedean Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

variable {K : MW.KSpace} (C : KOrbital.Data K) (i : K.family.Index)

private theorem single_mem_full (d : kComponentGeom C i) :
    (dual C).symm (Pi.single i d.val) ∈ kFullGeom C := by
  let L := (dual C).symm.toLinearMap.comp
    (LinearMap.single ℂ (fun j => (C j).orbital.Q →L[ℂ] ℂ) i)
  refine Submodule.iSup_induction (fun s => (C i).geomOver (part (kFullClasses K s) i))
    (motive := fun e => L e ∈ kFullGeom C) d.property ?_ ?_ ?_
  · intro s e he
    apply Submodule.mem_iSup_of_mem s
    apply (mem_over C (kFullClasses K s) _).mpr
    intro j
    change dual C ((dual C).symm (Pi.single i e)) j ∈ _
    rw [LinearEquiv.apply_symm_apply]
    by_cases hij : j = i
    · subst j
      simpa using he
    · rw [Pi.single_eq_of_ne hij]
      exact Submodule.zero_mem _
  · simp
  · intro e f he hf
    rw [map_add]
    exact Submodule.add_mem _ he hf

private theorem restrict_bijective :
    Function.Bijective (fun d : kFullGeom C => fun i => kComponentRestrict C i d) := by
  constructor
  · intro d e h
    apply Subtype.ext
    apply (dual C).injective
    funext i
    exact congrArg Subtype.val (congrFun h i)
  · intro d
    let _ := K.family.finite
    let _ := Fintype.ofFinite K.family.Index
    let v := fun i => (d i).val
    have hv : (dual C).symm v ∈ kFullGeom C := by
      rw [← LinearMap.sum_single_apply (fun i => (C i).orbital.Q →L[ℂ] ℂ) v, map_sum]
      exact Submodule.sum_mem _ fun i _ => single_mem_full C i (d i)
    refine ⟨⟨_, hv⟩, ?_⟩
    funext i
    apply Subtype.ext
    exact congrFun ((dual C).apply_symm_apply v) i

private theorem extend_coord (f : kComponentTests C i) :
    testCoord C _ (kExtendTest C i f) = inject C i (kComponentTestCoord C i f) := by
  induction f using TensorProduct.inductionOn with
  | tmul f n =>
    change coord C ((atComponent C i).symm n) • inject C i f =
      inject C i ((C i).haar.coord n • f)
    rw [map_smul]
    exact congrArg (fun z : ℂ => z • inject C i f) ((coord C).apply_symm_apply _)
  | add f g hf hg => simp only [map_add, hf, hg]

private theorem project_coord (d : kFullGeom C ⊗[ℂ] DualMes C) :
    kComponentDistCoord C i (kProjectDist C i d) = kComponentRestrict C i (distCoord C ↥(kFullGeom C) d) := by
  let _ := (C i).affine
  let _ := (C i).affineHom
  let _ := (C i).finiteType
  induction d using TensorProduct.inductionOn with
  | tmul d m =>
    change m ((atComponent C i).symm (HaarLine.vector (C i).D.dg)) • kComponentRestrict C i d =
      kComponentRestrict C i (m (vector C) • d)
    have hv : (atComponent C i).symm (HaarLine.vector (C i).D.dg) = vector C := by
      change (coord C).symm (HaarLine.coord (C i).D.dg (HaarLine.vector (C i).D.dg)) = _
      rw [HaarLine.coord_vector, HaarLine.ratio_self]
      rfl
    rw [hv, map_smul]
  | add d e hd he => simp only [map_add, hd, he]

private theorem project_bijective :
    Function.Bijective (fun d : kFullGeom C ⊗[ℂ] DualMes C => fun i => kProjectDist C i d) := by
  constructor
  · intro d e h
    apply (distCoord C ↥(kFullGeom C)).injective
    apply (restrict_bijective C).1
    funext i
    exact (project_coord C i d).symm.trans ((congrArg (kComponentDistCoord C i) (congrFun h i)).trans
      (project_coord C i e))
  · intro d
    obtain ⟨e, he⟩ := (restrict_bijective C).2 (fun i => kComponentDistCoord C i (d i))
    refine ⟨(distCoord C ↥(kFullGeom C)).symm e, ?_⟩
    funext i
    apply (kComponentDistCoord C i).injective
    rw [project_coord, LinearEquiv.apply_symm_apply]
    exact congrFun he i

private theorem fibre_coord (s : {x : K.points // K.Semisimple x})
    (d : geomOver C (kFullClasses K s) ⊗[ℂ] DualMes C) :
    (distCoord C ↥(kFullGeom C) (kGeomInclude C (kFullClasses K) s d)).val =
      (distCoord C ↥(geomOver C (kFullClasses K s)) d).val := by
  induction d using TensorProduct.inductionOn with
  | tmul d m => rfl
  | add d e hd he => simp only [map_add, Submodule.coe_add, hd, he]

theorem kRealComponent : KRealComponentStatement := by
  intro K C
  refine ⟨project_bijective C, fun i => ⟨?_, ?_⟩⟩
  · intro s d
    rw [project_coord, split_apply]
    change (distCoord C ↥(kFullGeom C) (kGeomInclude C (kFullClasses K) s d)).val.comp (inject C i) = _
    rw [fibre_coord C s (show geomOver C {t | K.Semisimple t ∧ K.Conjugate s.val t} ⊗[ℂ]
      DualMes C from d)]
  · intro f
    have hf : equiv C (testCoord C _ (kExtendTest C i f)) =
        Pi.single i (kComponentTestCoord C i f) := by
      rw [extend_coord]
      exact (equiv C).apply_symm_apply _
    refine ⟨by rw [hf, Pi.single_eq_same], fun j hji => by rw [hf, Pi.single_eq_of_ne hji], ?_⟩
    intro d
    change (distCoord C ↥(kFullGeom C) d).val (testCoord C _ (kExtendTest C i f)) =
      (kComponentDistCoord C i (kProjectDist C i d)).val (kComponentTestCoord C i f)
    rw [extend_coord, project_coord]
    rfl

end Langlands.Stabilization.Local.WeightedReal
