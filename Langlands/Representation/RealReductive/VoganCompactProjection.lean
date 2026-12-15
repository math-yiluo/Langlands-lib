import Langlands.Representation.RealReductive.Vogan.CompactTypes
import Langlands.Representation.RealReductive.CartanTraceBlocks
import Langlands.Representation.RealReductive.KTypeMultiplicityProof
import Langlands.Representation.RealReductive.CompactHighestInduction

/-! # Compact type projections detecting individual vectors -/

noncomputable section
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.Archimedean HarishChandraPair KFiniteDual KTypeMultiplicity
open scoped _root_.MonoidAlgebra
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (X : ModuleRep.{v,u,w} R.harishChandraPair)

local notation "K" => R.maximalCompact
local notation "ρ" => X.groupAction

/-- A pair of compact intertwiners splitting off one copy of a compact type. -/
structure VoganCompactProjection (τ : VoganCompactType.{u,v,z} R) where
  incl : τ.intertwiners X
  proj : X.groupAction.IntertwiningMap τ.module.groupAction
  left_inv : Function.LeftInverse proj incl

namespace VoganCompactType

theorem differential (τ : VoganCompactType.{u,v,z} R) :
    R.IsKTypeDifferential τ.module.groupAction τ.module.lieAction :=
  ⟨τ.module.isGKModule.2.1,τ.module.isGKModule.2.2.1⟩

theorem restriction_differential :
    R.IsKTypeDifferential X.groupAction (X.lieAction.comp R.kAlgebra.incl) :=
  ⟨X.isGKModule.2.1,fun γ Y h => X.isGKModule.2.2.1 γ Y h⟩

theorem intertwiner_lie (τ : VoganCompactType.{u,v,z} R) (f : τ.intertwiners X)
    (Y : R.kAlgebra) (x : τ.module.Space) :
    f (τ.module.lieAction Y x) = X.lieAction Y (f x) :=
  τ.differential.intertwine_lie (restriction_differential X) f Y x

theorem projection_lie (τ : VoganCompactType.{u,v,z} R)
    (f : X.groupAction.IntertwiningMap τ.module.groupAction) (Y : R.kAlgebra) (x : X.Space) :
    f (X.lieAction Y x) = τ.module.lieAction Y (f x) :=
  (restriction_differential X).intertwine_lie τ.differential f Y x

private theorem of_summand {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (K) V) [σ.IsIrreducible] (i : σ.IntertwiningMap (ρ))
    (p : (ρ).IntertwiningMap σ) (h : Function.LeftInverse p i) (x : X.Space) (hx : p x ≠ 0) :
    ∃ (τ : VoganCompactType.{u,v,0} R) (e : VoganCompactProjection X τ), e.proj x ≠ 0 := by
  obtain ⟨d,hd,hi,_⟩ := (restriction_differential X).summand σ i.toLinearMap p.toLinearMap h
    i.isIntertwining p.isIntertwining
  have hg : R.compactPair.IsGKModule σ d := by
    refine ⟨fun _ => inferInstanceAs (Module.Finite ℂ (FiniteVectors.orbitSpan σ _)),hd.1,hd.2,?_⟩
    intro k Y y
    apply h.injective
    rw [i.isIntertwining]
    change X.groupAction k (i.toLinearMap (d Y y)) = i.toLinearMap (d _ (σ k y))
    rw [hi,hi]
    change X.groupAction k (X.lieAction Y (i y)) = X.lieAction (R.pairAdjoint k Y) (i (σ k y))
    rw [i.isIntertwining]
    exact X.isGKModule.2.2.2 k Y (i y)
  have hir : IsIrreducibleGKModule σ d := by
    refine ⟨⟨p x,0,hx⟩,fun W hw _ => ?_⟩
    let S : Subrepresentation σ := ⟨W,fun k {_} h => hw k _ h⟩
    exact (eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  let T : ModuleRep R.compactPair := { Space := V, groupAction := σ, lieAction := d, isGKModule := hg }
  exact ⟨⟨T,inferInstanceAs (FiniteDimensional ℂ V),hir⟩,⟨i,p,h⟩,hx⟩

theorem exists_projection (x : X.Space) (hx : x ≠ 0) :
    ∃ (τ : VoganCompactType.{u,v,0} R) (e : VoganCompactProjection X τ), e.proj x ≠ 0 := by
  let : CompactSpace (K) := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let : IsSemisimpleModule ℂ[K] (ρ).asModule :=
    KFiniteDual.isSemisimpleModule X.isGKModule.1 X.isGKModule.2.1
  let y := (ρ).asModuleEquiv.symm x
  have hy : y ≠ 0 := (map_ne_zero_iff _ (ρ).asModuleEquiv.symm.injective).mpr hx
  let N := Submodule.span ℂ[K] ({y} : Set (ρ).asModule)
  have hn : N ≠ ⊥ := by
    intro e
    have hm : y ∈ N := Submodule.subset_span (Set.mem_singleton y)
    rw [e,Submodule.mem_bot] at hm
    exact hy hm
  obtain ⟨m,hm,hs⟩ := (IsSemisimpleModule.eq_bot_or_exists_simple_le N).resolve_left hn
  obtain ⟨p,hp⟩ := IsSemisimpleModule.extension_property m.subtype m.injective_subtype
    (LinearMap.id : m →ₗ[ℂ[K]] m)
  have hpy : p y ≠ 0 := by
    intro he
    have hle : N ≤ LinearMap.ker p := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he)
    let := IsSimpleModule.nontrivial ℂ[K] m
    obtain ⟨z,hz⟩ := exists_ne (0 : m)
    apply hz
    rw [← LinearMap.id_apply (R := ℂ[K]) z,← hp]
    exact hle (hm z.property)
  let := finiteDimensional_ofSubmodule' X.isGKModule.1 m
  let σ := matrixRep (subMatrix (Subrepresentation.ofSubmodule' m))
  let := isIrreducible_simpleCoord m
  let e := simpleCoordEquiv m
  let i := (Representation.IntertwiningMap.equivLinearMapAsModule σ (ρ)).symm
    (m.subtype.comp e.symm.toLinearMap)
  let q := (Representation.IntertwiningMap.equivLinearMapAsModule (ρ) σ).symm
    (e.toLinearMap.comp p)
  refine of_summand X σ i q ?_ x ?_
  · intro z
    change e ((p.comp m.subtype) (e.symm (σ.asModuleEquiv.symm z))) = σ.asModuleEquiv.symm z
    rw [hp,LinearMap.id_apply,e.apply_symm_apply]
  · exact (map_ne_zero_iff e e.injective).mpr hpy

end VoganCompactType
end Langlands.RealReductive
