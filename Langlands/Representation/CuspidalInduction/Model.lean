import Langlands.Representation.CuspidalInduction.CoverCuspidal
import Langlands.Representation.Parahoric.Coefficients.Average
import Langlands.Representation.Smooth.Transfer.SubquotientProof
/-! Remove the equal-universe restriction of the compact functors.
A cyclic quotient of the free vector space on G suffices. No topological
countability or admissibility assumption is needed for resizing. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Parahoric.Coefficients
universe u v w
variable {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {W : Type w} [AddCommGroup W] [Module κ W] {σ : Representation κ G W}

theorem cyclic_surj (irr : π.IsIrreducible) {v : V} (ne : v ≠ 0) :
    Function.Surjective (Finsupp.linearCombination κ (fun g => π g v)) := by
  let Y := Submodule.span κ (Set.range (fun g => π g v))
  have stable (g : G) : Y ≤ Y.comap (π g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨g*k,by simp only [map_mul,Module.End.mul_apply]⟩
  let S : Subrepresentation π := ⟨Y,fun g _ h => stable g h⟩
  rw [← LinearMap.range_eq_top,Finsupp.range_linearCombination]
  have e : S = ⊤ := by
    refine (eq_bot_or_eq_top S).resolve_left ?_
    intro h
    have mem : v ∈ S := Submodule.subset_span ⟨1,by simp⟩
    rw [h] at mem
    exact ne ((Submodule.mem_bot κ).mp mem)
  exact congrArg Subrepresentation.toSubmodule e

def conjugated (π : Representation κ G V) (a : V ≃ₗ[κ] W) : Representation κ G W where
  toFun g := a.toLinearMap.comp ((π g).comp a.symm.toLinearMap)
  map_one' := by ext w; simp
  map_mul' g h := by ext w; simp

def conjugacy (π : Representation κ G V) (a : V ≃ₗ[κ] W) :
    π.Equiv (conjugated π a) :=
  Representation.Equiv.mk a fun g => by ext v; simp [conjugated]

theorem map_irred (e : π.Equiv σ) (h : π.IsIrreducible) : σ.IsIrreducible := by
  let f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
  have hf : Function.Bijective f := e.toLinearEquiv.bijective
  rw [Representation.irreducible_iff_isSimpleModule_asModule] at h ⊢
  exact (f.isSimpleModule_iff_of_bijective hf).mp h

open Cover

theorem Cover.Vanishes.map {proper : Set (Subgroup G)}
    (h : Vanishes π proper) (e : π.Equiv σ) : Vanishes σ proper := by
  intro U hu
  constructor
  intro a b
  obtain ⟨v,rfl⟩ := Jacquet.mk_surjective σ U a
  obtain ⟨w,rfl⟩ := Jacquet.mk_surjective σ U b
  obtain ⟨x,hx⟩ := e.toLinearEquiv.surjective v
  obtain ⟨y,hy⟩ := e.toLinearEquiv.surjective w
  rw [← hx,← hy]
  exact congrArg (Jacquet.map U ⊥ bot_le e.toIntertwiningMap) ((h U hu).elim
    (Jacquet.mk π U x) (Jacquet.mk π U y))

theorem map_fixed (e : π.Equiv σ) {J : Subgroup G} {v : V} (h : v ∈ fixedVectors π J) :
    e.toLinearEquiv v ∈ fixedVectors σ J :=
  fun j => (e.toIntertwiningMap.isIntertwining _ _ j.val v).symm.trans (congrArg e.toLinearEquiv (h j))

theorem map_finite (e : π.Equiv σ) {J : Subgroup G} (h : FiniteDimensional κ (fixedVectors π J)) :
    FiniteDimensional κ (fixedVectors σ J) := by
  let f := (e.toLinearEquiv.symm.toLinearMap.comp (fixedVectors σ J).subtype).codRestrict
    (fixedVectors π J) (fun x => map_fixed e.symm x.property)
  exact FiniteDimensional.of_injective f
    (fun _ _ eq => Subtype.ext (e.toLinearEquiv.symm.injective (congrArg Subtype.val eq)))

variable [TopologicalSpace G]
structure Model (π : Representation κ G V) where
  obj : S κ G
  iso : π.Equiv obj.representation

def model (smooth : IsSmooth π) (irr : π.IsIrreducible) : Model π := by
  have h := (_root_.Representation.irreducible_iff_isSimpleModule_asModule π).mp irr
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra κ G) π.asModule
  let v := (exists_ne (0 : V)).choose
  let f := Finsupp.linearCombination κ (fun g => π g v)
  let a := (f.quotKerEquivOfSurjective (cyclic_surj irr (exists_ne (0 : V)).choose_spec)).symm
  let e := conjugacy π a
  exact ⟨SmoothRep.of (conjugated π a) (isSmooth_of_surjective e.toIntertwiningMap
    e.toLinearEquiv.surjective smooth),e⟩

end CuspidalInduction
