import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness
import Langlands.Representation.RealReductive.HilbertSubquotient
import Langlands.Representation.RealReductive.TensorHarishChandraCenter

/-! # Admissible Hilbert models of translated Harish-Chandra modules -/

noncomputable section

set_option autoImplicit false

open Langlands.Archimedean

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- The Hilbert action is admissible and its canonical Harish-Chandra module
is equivalent to the supplied algebraic module. -/
def HilbertRepresentation.IsAdmissibleModelFor
    (π : HilbertRepresentation.{v, w} G) (X : GKModule.{u, v, w'} R) : Prop :=
  IsAdmissibleLC π.action R.maximalCompact ∧ X.IsEquivalent (hilbertGKModule R π)

namespace GKModule

set_option backward.isDefEq.respectTransparency false in
/-- An algebraic submodule of an admissible Hilbert Harish-Chandra module has an
admissible Hilbert model obtained by taking the closure of its image. -/
theorem exists_admissibleHilbertModel_of_injectiveIntertwiner
    {π : HilbertRepresentation.{v, w} G} {X : GKModule.{u, v, w'} R}
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    {i : X.Space →ₗ[ℂ] (hilbertGKModule R π).Space}
    (hi : X.IsIntertwiner (hilbertGKModule R π) i) (hinj : Function.Injective i) :
    ∃ δ : HilbertRepresentation.{v, w} G, δ.IsAdmissibleModelFor X := by
  let U := LinearMap.range i
  have hU : IsGKSubmodule (hilbertGKModule R π).compactAction (hilbertGKModule R π).lieAction U := by
    constructor
    · rintro k _ ⟨x, rfl⟩
      exact ⟨X.compactAction k x, hi.1 k x⟩
    · rintro Z _ ⟨x, rfl⟩
      exact ⟨X.lieAction Z x, hi.2 Z x⟩
  let hπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let δ := subRep R π hadm hπ U hU
  obtain ⟨j, hj, hjinj, hjrange⟩ := exists_intertwiner_subRep R π hadm hπ U hU
  have hr : LinearMap.range j = LinearMap.range i := hjrange
  let e : (hilbertGKModule R δ).Space ≃ₗ[ℂ] X.Space :=
    (LinearEquiv.ofInjective j hjinj).trans
      ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective i hinj).symm)
  have he (x : (hilbertGKModule R δ).Space) : i (e x) = j x := by
    have h := (LinearEquiv.ofInjective i hinj).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hr) ((LinearEquiv.ofInjective j hjinj) x))
    exact congrArg Subtype.val h
  have heq : (hilbertGKModule R δ).IsEquivalent X := by
    refine ⟨e, ⟨fun k x => hinj ?_, fun Z x => hinj ?_⟩⟩
    · change i (e ((hilbertGKModule R δ).compactAction k x)) = i (X.compactAction k (e x))
      rw [he, hi.1, he]
      exact hj.1 k x
    · change i (e ((hilbertGKModule R δ).lieAction Z x)) = i (X.lieAction Z (e x))
      rw [he, hi.2, he]
      exact hj.2 Z x
  exact ⟨δ, isAdmissibleLC_subRep R π hadm hπ U hU, heq.symm⟩

/-- An algebraic quotient of an admissible Hilbert Harish-Chandra module has an
admissible Hilbert model obtained by quotienting by the closure of its kernel. -/
theorem exists_admissibleHilbertModel_of_surjectiveIntertwiner
    {π : HilbertRepresentation.{v, w} G} {X : GKModule.{u, v, w'} R}
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    {q : (hilbertGKModule R π).Space →ₗ[ℂ] X.Space}
    (hq : (hilbertGKModule R π).IsIntertwiner X q) (hsurj : Function.Surjective q) :
    ∃ δ : HilbertRepresentation.{v, w} G, δ.IsAdmissibleModelFor X := by
  let U := LinearMap.ker q
  have hU : IsGKSubmodule (hilbertGKModule R π).compactAction (hilbertGKModule R π).lieAction U := by
    constructor
    · intro k x hx
      rw [LinearMap.mem_ker, hq.1, LinearMap.mem_ker.mp hx, map_zero]
    · intro Z x hx
      rw [LinearMap.mem_ker, hq.2, LinearMap.mem_ker.mp hx, map_zero]
  let hπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let δ := quotientRep R π hadm hπ U hU
  obtain ⟨p, hp, hpsurj, hpker⟩ := exists_intertwiner_quotientRep R π hadm hπ U hU
  have hqeq := isEquivalent_quotientOf U hU q hq hsurj rfl
  have hpeq := isEquivalent_quotientOf (M := hilbertGKModule R π) (N := hilbertGKModule R δ)
    U hU p hp hpsurj hpker
  exact ⟨δ, isAdmissibleLC_quotientRep R π hadm hπ U hU, hqeq.symm.trans hpeq⟩

/-- Translation of an admissible Hilbert Harish-Chandra module by a finite-dimensional
Hilbert representation has an admissible Hilbert model on a closed invariant subspace of
the Hilbert tensor product. -/
theorem exists_admissibleHilbertModel_translation
    (π F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]
    (hadm : IsAdmissibleLC π.action R.maximalCompact) (hR : R.IsInnerType)
    (χ : R.envelopingCenter → ℂ) :
    ∃ δ : HilbertRepresentation.{v, w} G, δ.IsAdmissibleModelFor
      ((hilbertGKModule R π).translation (hilbertGKModule R F) χ hR) := by
  let X := hilbertGKModule R π
  let E := hilbertGKModule R F
  let τ := F.tensorFiniteDimensional π
  let hπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let hF := isHarishChandraModuleOf_harishChandra R F.toFrechet
  let e := tensorHarishChandraEquiv hπ hF hadm
  let i : (X.translation E χ hR).Space →ₗ[ℂ] (hilbertGKModule R τ).Space :=
    e.toLinearMap.comp (generalizedEigenspace (X.tensor E).lieAction χ).subtype
  have hi : (X.translation E χ hR).IsIntertwiner (hilbertGKModule R τ) i :=
    ⟨fun k x => tensorHarishChandraEquiv_compact hπ hF hadm k x.val,
      fun Z x => tensorHarishChandraEquiv_lie hπ hF hadm Z x.val⟩
  exact exists_admissibleHilbertModel_of_injectiveIntertwiner
    (F.isAdmissible_tensorFiniteDimensional π R.maximalCompact hadm) hi
    (e.injective.comp Subtype.val_injective)

end GKModule

end Langlands.RealReductive
