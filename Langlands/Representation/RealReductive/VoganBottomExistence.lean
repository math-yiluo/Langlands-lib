import Langlands.Representation.RealReductive.VoganBottomExtension
import Langlands.Representation.RealReductive.VoganCompactProjection
import Langlands.Representation.RealReductive.VoganCompactResolution

/-! # Existence of the compact bottom and refinement of the covered family -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.Archimedean HarishChandraPair KFiniteDual KTypeMultiplicity
open scoped _root_.MonoidAlgebra
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (X : ModuleRep.{v,u,w} R.compactPair)
local notation "K" => R.maximalCompact
local notation "ρ" => X.groupAction

/-- A small irreducible compact type split off from a module of the compact pair. -/
structure CompactModuleProjection where
  target : VoganCompactType.{u,v,0} R
  incl : target.module.groupAction.IntertwiningMap X.groupAction
  proj : X.groupAction.IntertwiningMap target.module.groupAction
  left_inv : Function.LeftInverse proj incl

namespace CompactModuleProjection

theorem differential : R.IsKTypeDifferential X.groupAction X.lieAction :=
  ⟨X.isGKModule.2.1,X.isGKModule.2.2.1⟩

theorem lie (D : CompactModuleProjection X) (Y : R.kAlgebra) (x : X.Space) :
    D.proj (X.lieAction Y x) = D.target.module.lieAction Y (D.proj x) :=
  (differential X).intertwine_lie D.target.differential D.proj Y x

private theorem of_summand {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ (K) V) [σ.IsIrreducible] (i : σ.IntertwiningMap (ρ))
    (p : (ρ).IntertwiningMap σ) (h : Function.LeftInverse p i) (x : X.Space) (hx : p x ≠ 0) :
    ∃ D : CompactModuleProjection X, D.proj x ≠ 0 := by
  obtain ⟨d,hd,_,_⟩ := (differential X).summand σ i.toLinearMap p.toLinearMap h
    i.isIntertwining p.isIntertwining
  have hg : R.compactPair.IsGKModule σ d :=
    ⟨fun _ => inferInstanceAs (Module.Finite ℂ (FiniteVectors.orbitSpan σ _)),
      hd.1,hd.2,fun k Y y => hd.map_apply_conj k Y y⟩
  have hir : IsIrreducibleGKModule σ d := by
    refine ⟨⟨p x,0,hx⟩,fun W hw _ => ?_⟩
    let S : Subrepresentation σ := ⟨W,fun k {_} h => hw k _ h⟩
    exact (eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)
  let T : ModuleRep R.compactPair := { Space := V, groupAction := σ, lieAction := d, isGKModule := hg }
  exact ⟨⟨⟨T,inferInstanceAs (FiniteDimensional ℂ V),hir⟩,i,p,h⟩,hx⟩

set_option maxHeartbeats 800000 in
theorem exists_detecting (x : X.Space) (hx : x ≠ 0) :
    ∃ D : CompactModuleProjection X, D.proj x ≠ 0 := by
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

end CompactModuleProjection
namespace VoganCharacterData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,0} Q.levi.group}

theorem IsFineCompactLabel.exists_compactBottom (hm : γ.IsFineCompactLabel Q P δ ν μ)
    (h : Q.HasRootGeometry γ.cartan γ.weight) : ∃ τ, Q.HasCompactBottom μ τ := by
  obtain ⟨T,g,hg,hi,hn⟩ := hm.exists_bottom_module h
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra! h0
    exact hg (LinearMap.ext h0)
  obtain ⟨D,hD⟩ := CompactModuleProjection.exists_detecting T (g x) hx
  refine ⟨D.target,D.proj.toLinearMap.comp g,fun a y => ?_,fun he => hD ?_,fun E he y => ?_⟩
  · change Q.transferDeterminant a • D.proj (g (μ.module.groupAction a y)) =
      D.target.module.groupAction (Q.levi.compactInclusion a) (D.proj (g y))
    rw [← map_smul,hi]
    exact D.proj.isIntertwining _ _ _ _
  · exact LinearMap.congr_fun he x
  · change D.target.module.lieAction E (D.proj (g y)) = 0
    rw [← D.lie T,hn E he,map_zero]

theorem HasThetaStableData.coveredFamily_decomposition (h : γ.HasThetaStableData Q P δ ν) :
    γ.IsRefinedStandardDecomposition (HasThetaStableData.coveredFamily.{u,v,w} h).total
      (HasThetaStableData.coveredFamily.{u,v,w} h).pieces :=
  h.refined_of_bottom_existence (fun _ hm => hm.exists_compactBottom h.1)

end VoganCharacterData
end Langlands.RealReductive
