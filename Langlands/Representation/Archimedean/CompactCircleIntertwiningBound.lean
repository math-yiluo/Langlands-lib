import Langlands.Representation.Archimedean.ExteriorPowerCircleWeights
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Intertwining

/-! # Bounding compact intertwiners by a circle weight -/

noncomputable section

open Module
open scoped MonoidAlgebra

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K V W : Type*} [Monoid K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
  (c : Circle →* K)

private theorem intertwining_mem_circleWeightSpace (f : ρ.IntertwiningMap σ) {l : ℤ} {v : V}
    (hv : v ∈ circleWeightSpace (fun z => ρ (c z)) l) :
    f v ∈ circleWeightSpace (fun z => σ (c z)) l := by
  refine mem_circleWeightSpace.mpr (fun z => ?_)
  rw [← f.isIntertwining ρ σ, mem_circleWeightSpace.mp hv z, map_smul]

private theorem exists_intertwining_preimage_circleWeightSpace (hρ : ρ.IsSemisimpleRepresentation)
    (f : ρ.IntertwiningMap σ) {l : ℤ} {w : W}
    (hwr : w ∈ f.range) (hw : w ∈ circleWeightSpace (fun z => σ (c z)) l) :
    ∃ v ∈ circleWeightSpace (fun z => ρ (c z)) l, f v = w := by
  let : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  let F := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f
  let w' : LinearMap.range F := ⟨σ.asModuleEquiv.symm w, hwr⟩
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property F.rangeRestrict
    F.surjective_rangeRestrict (LinearMap.id : LinearMap.range F →ₗ[ℂ[K]] LinearMap.range F)
  refine ⟨ρ.asModuleEquiv (s w'), mem_circleWeightSpace.mpr (fun z => ?_), ?_⟩
  · have h (z : Circle) : (MonoidAlgebra.single (c z) (1 : ℂ)) • w' =
        (MonoidAlgebra.single (1 : K) ((z : ℂ) ^ l)) • w' := by
      apply Subtype.ext
      apply σ.asModuleEquiv.injective
      simpa only [Submodule.coe_smul, Representation.asModuleEquiv_map_smul,
        Representation.asAlgebraHom_single, LinearMap.smul_apply, one_smul, map_one,
        Module.End.one_apply, w', LinearEquiv.apply_symm_apply] using mem_circleWeightSpace.mp hw z
    have he := congrArg (fun y => ρ.asModuleEquiv (s y)) (h z)
    simpa only [map_smul, Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, one_smul, map_one, Module.End.one_apply] using he
  · exact congrArg (fun y : LinearMap.range F => σ.asModuleEquiv y.val) (LinearMap.congr_fun hs w')

/-- Every intertwiner has range in the specified type if all other irreducible
target types have a circle weight larger than the upper bound of the source. -/
theorem intertwining_range_le_of_circleWeightBound (hρ : ρ.IsSemisimpleRepresentation)
    (S₀ : Subrepresentation σ) (m : ℤ)
    (hρbound : ∀ k > m, circleWeightSpace (fun z => ρ (c z)) k = ⊥)
    (hσbound : ∀ S : Subrepresentation σ, IsAtom S → S ≠ S₀ →
      ∃ (k : ℤ) (x : W), m < k ∧ x ≠ 0 ∧ x ∈ S ∧
        x ∈ circleWeightSpace (fun z => σ (c z)) k)
    (f : ρ.IntertwiningMap σ) : f.range ≤ S₀ := by
  let : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  let F := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f
  let : IsSemisimpleModule ℂ[K] (LinearMap.range F) := IsSemisimpleModule.range F
  let P := LinearMap.range F
  have htop : (⊤ : Submodule ℂ[K] P) ≤ S₀.asSubmodule.comap P.subtype := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top]
    refine sSup_le fun A hA => ?_
    let : IsSimpleModule ℂ[K] A := hA
    let B := A.map P.subtype
    let S : Subrepresentation σ := Subrepresentation.ofSubmodule' B
    have hB : IsSimpleModule ℂ[K] B := by
      change IsSimpleModule ℂ[K] (A.map P.subtype)
      exact (A.equivMapOfInjective P.subtype P.subtype_injective).isSimpleModule_iff.mp hA
    have hS : IsAtom S :=
      (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)).symm.isAtom_iff B |>.mpr
        (isSimpleModule_iff_isAtom.mp hB)
    have heq : S = S₀ := by
      by_contra hn
      obtain ⟨k, x, hk, hx, hxS, hxk⟩ := hσbound S hS hn
      have hxB : σ.asModuleEquiv.symm x ∈ B := hxS
      obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hxB
      have hyx : σ.asModuleEquiv y.val = x :=
        (congrArg σ.asModuleEquiv hy).trans (σ.asModuleEquiv.apply_symm_apply x)
      have hyr : σ.asModuleEquiv y.val ∈ f.range := y.property
      obtain ⟨v, hv, he⟩ :=
        exists_intertwining_preimage_circleWeightSpace c hρ f (hyx ▸ hyr) hxk
      rw [hρbound k hk, Submodule.mem_bot] at hv
      apply hx
      rw [← he, hv, map_zero]
    intro x hx
    change x.val ∈ S₀.asSubmodule
    rw [← heq]
    exact Submodule.mem_map_of_mem hx
  intro w hw
  let w' : P := ⟨σ.asModuleEquiv.symm w, hw⟩
  exact htop (show w' ∈ (⊤ : Submodule ℂ[K] P) from Submodule.mem_top)

/-- If the range of every intertwiner lies in a fixed subrepresentation,
restrict the intertwiners to the corresponding circle weight spaces. -/
def intertwiningRestrictCircleWeight (S₀ : Subrepresentation σ) (m : ℤ)
    (hr : ∀ f : ρ.IntertwiningMap σ, f.range ≤ S₀) :
    (ρ.IntertwiningMap σ) →ₗ[ℂ]
      ((circleWeightSpace (fun z => ρ (c z)) m) →ₗ[ℂ]
        (circleWeightSpace (fun z => S₀.toRepresentation (c z)) m)) where
  toFun f :=
    { toFun := fun v =>
        ⟨⟨f v, hr f ⟨v, rfl⟩⟩, mem_circleWeightSpace.mpr fun z =>
          Subtype.ext (mem_circleWeightSpace.mp
            (intertwining_mem_circleWeightSpace c f v.property) z)⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add f (x : V) (y : V)))
      map_smul' := fun a x => Subtype.ext (Subtype.ext (map_smul f a (x : V))) }
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

/-- When the only possible image type is irreducible and contains a nonzero
vector of weight `m`, an intertwiner is determined by its restriction to
that weight in the source. -/
theorem finrank_intertwiningMap_le_of_circleWeightBound [FiniteDimensional ℂ V]
    (hρ : ρ.IsSemisimpleRepresentation) (S₀ : Subrepresentation σ)
    [FiniteDimensional ℂ S₀.toSubmodule] (hS₀ : IsAtom S₀) (m : ℤ)
    (hρbound : ∀ k > m, circleWeightSpace (fun z => ρ (c z)) k = ⊥)
    (hσbound : ∀ S : Subrepresentation σ, IsAtom S → S ≠ S₀ →
      ∃ (k : ℤ) (x : W), m < k ∧ x ≠ 0 ∧ x ∈ S ∧
        x ∈ circleWeightSpace (fun z => σ (c z)) k)
    (hm : ∃ x ∈ circleWeightSpace (fun z => S₀.toRepresentation (c z)) m,
      (x : S₀.toSubmodule) ≠ 0) :
    finrank ℂ (ρ.IntertwiningMap σ) ≤
      finrank ℂ (circleWeightSpace (fun z => ρ (c z)) m) *
        finrank ℂ (circleWeightSpace (fun z => S₀.toRepresentation (c z)) m) := by
  let U := circleWeightSpace (fun z => ρ (c z)) m
  let T := circleWeightSpace (fun z => S₀.toRepresentation (c z)) m
  have hr (f : ρ.IntertwiningMap σ) : f.range ≤ S₀ :=
    intertwining_range_le_of_circleWeightBound c hρ S₀ m hρbound hσbound f
  let R := intertwiningRestrictCircleWeight c S₀ m hr
  have hzero (f : ρ.IntertwiningMap σ) (hf : R f = 0) : f = 0 := by
    have hfvan : ∀ v : U, f v = 0 := by
      intro v
      have he := LinearMap.congr_fun hf v
      exact congrArg (fun y : T => (y.val : W)) he
    rcases hS₀.le_iff.mp (hr f) with hzero | hrange
    · apply Representation.IntertwiningMap.ext
      exact LinearMap.range_eq_bot.mp (congrArg Subrepresentation.toSubmodule hzero)
    · obtain ⟨x, hx, hn⟩ := hm
      have hxr : (x : W) ∈ f.range := hrange.symm ▸ x.property
      obtain ⟨v, hv, he⟩ := exists_intertwining_preimage_circleWeightSpace c hρ f hxr
        (mem_circleWeightSpace.mpr fun z =>
          congrArg Subtype.val (mem_circleWeightSpace.mp hx z))
      exact (hn (Subtype.ext (he.symm.trans (hfvan ⟨v, hv⟩)))).elim
  have hR : Function.Injective R := by
    intro f g h
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, h, sub_self]
  exact (LinearMap.finrank_le_finrank_of_injective hR).trans_eq (Module.finrank_linearMap ℂ ℂ U T)

end Langlands.Archimedean
