import Langlands.Representation.RealReductive.ZuckermanCochainLifting

/-! # Compact multiplicities and relative Lie algebra cohomology -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K E M N L : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [LieRing L] [LieAlgebra ℂ L]

/-- A realization of `N` as the space of compact intertwiners from `E` to `M`,
compatible with the Lie actions. -/
structure MultiplicityData (π : L →ₗ⁅ℂ⁆ Module.End ℂ M) (σ : Representation ℂ K M)
    (τ : Representation ℂ K E) (ν : L →ₗ⁅ℂ⁆ Module.End ℂ N) where
  commute : ∀ X k m, π X (σ k m) = σ k (π X m)
  eval : E →ₗ[ℂ] N →ₗ[ℂ] M
  group : ∀ k e n, eval (τ k e) n = σ k (eval e n)
  lie : ∀ X e n, π X (eval e n) = eval e (ν X n)
  separate : ∀ {n n'}, (∀ e, eval e n = eval e n') → n = n'
  realize : ∀ f : E →ₗ[ℂ] M, (∀ k e, f (τ k e) = σ k (f e)) → ∃ n, ∀ e, eval e n = f e

namespace MultiplicityData

variable {π : L →ₗ⁅ℂ⁆ Module.End ℂ M} {σ : Representation ℂ K M}
  {τ : Representation ℂ K E} {ν : L →ₗ⁅ℂ⁆ Module.End ℂ N}
  (D : MultiplicityData π σ τ ν) (s : LieSubalgebra ℂ L) (q : ℕ)

/-- Realize a family of cochains by a single cochain with multiplicity-space values. -/
theorem realize_cochains (f : E →ₗ[ℂ] (L [⋀^Fin q]→ₗ[ℂ] M))
    (hf : ∀ k e x, f (τ k e) x = σ k (f e x))
    (hr : ∀ e, f e ∈ relativeCochains π s q) :
    ∃ z ∈ relativeCochains ν s q, ∀ e x, D.eval e (z x) = f e x := by
  have h (x : Fin q → L) : ∃ n, ∀ e, D.eval e n = f e x :=
    D.realize { toFun e := f e x
                map_add' e e' := by simp
                map_smul' c e := by simp } (fun k e => hf k e x)
  choose a ha using h
  let z : L [⋀^Fin q]→ₗ[ℂ] N := {
    toFun := a
    map_update_add' x i u v := D.separate fun e => by simp [ha]
    map_update_smul' x i c u := D.separate fun e => by simp [ha]
    map_eq_zero_of_eq' x i j hij hne := D.separate fun e => by
      rw [ha, map_zero, (f e).map_eq_zero_of_eq x hij hne] }
  have he (e : E) (x : Fin q → L) : D.eval e (z x) = f e x := ha x e
  refine ⟨z, ?_, he⟩
  rw [mem_relativeCochains_iff]
  refine ⟨fun x i hi => D.separate fun e => ?_, fun Y hY x => D.separate fun e => ?_⟩
  · rw [he, map_zero, ((mem_relativeCochains_iff π s q (f e)).mp (hr e)).1 x i hi]
  · rw [← D.lie, he, ((mem_relativeCochains_iff π s q (f e)).mp (hr e)).2 Y hY, map_sum]
    simp only [he]

theorem differential_eval (z : L [⋀^Fin q]→ₗ[ℂ] N) (e : E) (x : Fin (q + 1) → L) :
    D.eval e (chevalleyEilenbergDifferential ν q z x) =
      chevalleyEilenbergDifferential π q ((D.eval e).compAlternatingMap z) x :=
  (differential_postcompose q (D.eval e) (fun X => D.lie X e) z x).symm

/-- Evaluating a multiplicity-space cocycle on vectors of the compact representation. -/
def family (z : relativeCocycles ν s q) : E →ₗ[ℂ] relativeCocycles π s q where
  toFun e := onCocycles s q (D.eval e) (fun X => D.lie X e) z
  map_add' e e' := cocycles_ext s q fun x => by simp
  map_smul' c e := cocycles_ext s q fun x => by simp

@[simp] theorem family_apply (z : relativeCocycles ν s q) (e : E) (x : Fin q → L) :
    (D.family s q z e).val x = D.eval e (z.val x) := rfl

/-- The cocycle family, projected to cohomology. -/
def toIntertwiner : relativeCocycles ν s q →ₗ[ℂ]
    τ.IntertwiningMap (inducedGroup q s σ D.commute) where
  toFun z := {
    toLinearMap := (relativeCoboundaries π s q).mkQ.comp (D.family s q z)
    isIntertwining' k := by
      apply LinearMap.ext
      intro e
      simp only [LinearMap.comp_apply, inducedGroup_mkQ]
      apply congrArg (relativeCoboundaries π s q).mkQ
      exact cocycles_ext s q fun x => D.group k e _ }
  map_add' z z' := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro e
    change (relativeCoboundaries π s q).mkQ (D.family s q (z + z') e) =
      (relativeCoboundaries π s q).mkQ (D.family s q z e) +
      (relativeCoboundaries π s q).mkQ (D.family s q z' e)
    rw [← map_add]
    apply congrArg (relativeCoboundaries π s q).mkQ
    exact cocycles_ext s q fun x => by simp
  map_smul' c z := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro e
    change (relativeCoboundaries π s q).mkQ (D.family s q (c • z) e) =
      c • (relativeCoboundaries π s q).mkQ (D.family s q z e)
    rw [← map_smul]
    apply congrArg (relativeCoboundaries π s q).mkQ
    exact cocycles_ext s q fun x => by simp

@[simp] theorem toIntertwiner_apply (z : relativeCocycles ν s q) (e : E) :
    D.toIntertwiner s q z e = (relativeCoboundaries π s q).mkQ (D.family s q z e) := rfl

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {I : Type*} [LieRing I] [LieAlgebra ℂ I] {d : I →ₗ⁅ℂ⁆ Module.End ℂ M}
  {P : HarishChandraPair K I} [FiniteDimensional ℂ L]

theorem surjective_toIntertwiner (h : P.IsGKModule σ d) :
    Function.Surjective (D.toIntertwiner s q) := by
  intro f
  obtain ⟨r, hr, hp⟩ := lift_classes s q D.commute h τ f.toLinearMap
    (Representation.IntertwiningMap.isIntertwining _ _ f)
  obtain ⟨z, hz, he⟩ := D.realize_cochains s q ((relativeCocycles π s q).subtype.comp r)
    hr (fun e => (r e).property.1)
  have he' (e : E) : (D.eval e).compAlternatingMap z = (r e).val :=
    AlternatingMap.ext (he e)
  have hc : z ∈ relativeCocycles ν s q := by
    refine ⟨hz, LinearMap.mem_ker.mpr ?_⟩
    funext x
    apply D.separate
    intro e
    rw [D.differential_eval, he', LinearMap.mem_ker.mp (r e).property.2]
    exact (map_zero (D.eval e)).symm
  refine ⟨⟨z, hc⟩, Representation.IntertwiningMap.ext (LinearMap.ext fun e => ?_)⟩
  change D.toIntertwiner s q ⟨z, hc⟩ e = f.toLinearMap e
  rw [toIntertwiner_apply, ← hp]
  exact congrArg (relativeCoboundaries π s q).mkQ (Subtype.ext (he' e))

theorem ker_toIntertwiner (h : P.IsGKModule σ d) :
    LinearMap.ker (D.toIntertwiner s q) = relativeCoboundaries ν s q := by
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    have hb (e : E) : D.family s q z e ∈ relativeCoboundaries π s q := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change D.toIntertwiner s q z e = 0
      rw [hz]
      rfl
    cases q with
    | zero =>
      rw [relativeCoboundaries, Submodule.mem_bot]
      apply cocycles_ext s 0
      intro x
      apply D.separate
      intro e
      have he := hb e
      rw [relativeCoboundaries, Submodule.mem_bot] at he
      rw [← family_apply, he]
      exact (map_zero (D.eval e)).symm
    | succ q =>
      obtain ⟨r, hr, hp⟩ := lift_boundaries s q D.commute h τ (D.family s (q + 1) z)
        (fun g e x => D.group g e _) hb
      obtain ⟨w, hw, he⟩ := D.realize_cochains s q ((relativeCochains π s q).subtype.comp r)
        hr (fun e => (r e).property)
      refine ⟨w, hw, ?_⟩
      funext x
      apply D.separate
      intro e
      have he' : (D.eval e).compAlternatingMap w = (r e).val := AlternatingMap.ext (he e)
      rw [D.differential_eval, he', hp, family_apply]
  · intro hz
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro e
    change (relativeCoboundaries π s q).mkQ (D.family s q z e) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (onCocycles_mem s q (D.eval e) (fun X => D.lie X e) hz)

/-- Taking compact intertwiners commutes with relative cohomology. -/
def equiv (h : P.IsGKModule σ d) :
    relativeLieAlgebraCohomology ν s q ≃ₗ[ℂ]
      τ.IntertwiningMap (inducedGroup q s σ D.commute) :=
  (Submodule.quotEquivOfEq _ _ (D.ker_toIntertwiner s q h).symm).trans
    ((D.toIntertwiner s q).quotKerEquivOfSurjective (D.surjective_toIntertwiner s q h))

@[simp] theorem equiv_mkQ_apply (h : P.IsGKModule σ d) (z : relativeCocycles ν s q) (e : E) :
    D.equiv s q h ((relativeCoboundaries ν s q).mkQ z) e =
      (relativeCoboundaries π s q).mkQ (D.family s q z e) := rfl

end MultiplicityData

end Langlands.RealReductive.Zuckerman
