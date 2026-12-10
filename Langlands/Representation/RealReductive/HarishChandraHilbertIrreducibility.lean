import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.Archimedean.GKHilbertIrreducibility

/-! # Irreducibility of a unitary Hilbert representation from its Harish-Chandra module -/

noncomputable section

open scoped TensorProduct Topology
open Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w z

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

section Intertwining

variable {π : FrechetRepresentation.{v, w} G} {σ : FrechetRepresentation.{v, z} G}
  (T : π.Space →L[ℂ] σ.Space) (hT : ∀ g x, T (π.action g x) = σ.action g (T x))

include hT

private theorem hasLieDerivativeFrechet_map_of_intertwines
    {X : R.lieAlgebra} {x y : π.Space} (h : HasLieDerivativeFrechet R π X x y) :
    HasLieDerivativeFrechet R σ X (T x) (T y) := by
  refine ((T.continuous.tendsto y).comp h).congr fun t => ?_
  simp only [Function.comp_apply, ContinuousLinearMap.map_smul_of_tower, map_sub, hT]

private theorem iteratedLieDerivativeFrechet_map_of_intertwines
    {x : π.Space} (hx : x ∈ smoothVectorsFrechet R π) (Xs : List R.lieAlgebra) :
    iteratedLieDerivativeFrechet R σ Xs (T x) = T (iteratedLieDerivativeFrechet R π Xs x) := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    have h := hasLieDerivativeFrechet_map_of_intertwines R T hT
      (((mem_smoothVectorsFrechet_iff R π x).mp hx Xs).1 X)
    rw [iteratedLieDerivativeFrechet_cons, ih, h.lieDerivativeFrechet_eq]

private theorem mapsTo_harishChandraSpace_of_intertwines {x : π.Space}
    (hx : x ∈ harishChandraSpace R π) : T x ∈ harishChandraSpace R σ := by
  let TK : Representation.IntertwiningMap (π.linearRepresentation.comp R.maximalCompact.subtype)
      (σ.linearRepresentation.comp R.maximalCompact.subtype) :=
    ⟨T.toLinearMap, fun k => LinearMap.ext (hT k)⟩
  refine (mem_harishChandraSpace_iff R σ _).mpr ⟨(HarishChandraSpace.kFinite hx).map TK, ?_⟩
  have hs := (mem_smoothVectorsFrechet_iff R π x).mp (HarishChandraSpace.smooth hx)
  have he := iteratedLieDerivativeFrechet_map_of_intertwines R T hT (HarishChandraSpace.smooth hx)
  intro Xs
  refine ⟨fun X => ?_, ?_⟩
  · rw [he Xs, he (X :: Xs)]
    exact hasLieDerivativeFrechet_map_of_intertwines R T hT ((hs Xs).1 X)
  · rw [he Xs]
    exact (T.continuous.comp (hs Xs).2).congr fun g => hT g _

/-- A continuous linear intertwiner restricts to the smooth compact-finite vectors. -/
def harishChandraMapOfIntertwiner :
    harishChandraSpace R π →ₗ[ℂ] harishChandraSpace R σ :=
  (T.toLinearMap.domRestrict (harishChandraSpace R π)).codRestrict (harishChandraSpace R σ)
    fun x => mapsTo_harishChandraSpace_of_intertwines R T hT x.property

/-- The restricted intertwiner commutes with the compact group action. -/
theorem harishChandraMapOfIntertwiner_k (k : R.maximalCompact) (x : harishChandraSpace R π) :
    harishChandraMapOfIntertwiner R T hT (harishChandraKAction R π k x) =
      harishChandraKAction R σ k (harishChandraMapOfIntertwiner R T hT x) :=
  Subtype.ext (hT k x)

/-- The restricted intertwiner commutes with the complex Lie action. -/
theorem harishChandraMapOfIntertwiner_lie (X : R.complexLieAlgebra) (x : harishChandraSpace R π) :
    harishChandraMapOfIntertwiner R T hT (harishChandraLieAction R π X x) =
      harishChandraLieAction R σ X (harishChandraMapOfIntertwiner R T hT x) := by
  induction X using TensorProduct.inductionOn with
  | tmul c X =>
    rw [harishChandraLieAction_tmul, harishChandraLieAction_tmul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 1
    apply Subtype.ext
    have h := hasLieDerivativeFrechet_map_of_intertwines R T hT
      (hasLieDerivativeFrechet_of_mem (HarishChandraSpace.smooth x.property) X)
    exact h.lieDerivativeFrechet_eq.symm
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end Intertwining

/-- A unitary Hilbert representation with irreducible Harish-Chandra module is topologically
irreducible. Orthogonal projection onto a closed invariant subspace restricts to an
endomorphism of the Harish-Chandra module, which is dense in the Hilbert space. -/
theorem HilbertRepresentation.isIrreducible_of_harishChandra
    {H : HilbertRepresentation.{v, w} G} (hH : H.IsUnitary)
    (hirr : IsIrreducibleGKModule (harishChandraKAction R H.toFrechet)
      (harishChandraLieAction R H.toFrechet)) :
    H.IsIrreducible := by
  let : Nontrivial (harishChandraSpace R H.toFrechet) := hirr.1
  refine ⟨(harishChandraSpace R H.toFrechet).subtype_injective.nontrivial, fun W hW hstable => ?_⟩
  let : CompleteSpace W := hW.completeSpace_coe
  let P := W.starProjection
  have hP (g : G) (x : H.toFrechet.Space) : P (H.toFrechet.action g x) = H.toFrechet.action g (P x) :=
    starProjection_commutes_of_invariant H.action W hW hstable hH g x
  let T := harishChandraMapOfIntertwiner R (π := H.toFrechet) (σ := H.toFrechet) P hP
  have hR : LinearMap.range T = ⊥ ∨ LinearMap.range T = ⊤ := by
    apply hirr.2
    · rintro k _ ⟨x, rfl⟩
      exact ⟨_, harishChandraMapOfIntertwiner_k R (σ := H.toFrechet) P hP k x⟩
    · rintro X _ ⟨x, rfl⟩
      exact ⟨_, harishChandraMapOfIntertwiner_lie R (σ := H.toFrechet) P hP X x⟩
  let S : Set H.Space := (harishChandraSpace R H.toFrechet : Set H.toFrechet.Space)
  have hd : Dense S := dense_harishChandraSpace R H.toFrechet
  rcases hR with hbot | htop
  · left
    have hz : S ⊆ {x | P x = 0} := by
      intro x hx
      have hx' : T ⟨x, hx⟩ ∈ LinearMap.range T := ⟨⟨x, hx⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at hx'
      exact congrArg Subtype.val hx'
    have hclosure := closure_minimal hz (isClosed_eq P.continuous continuous_const)
    rw [hd.closure_eq] at hclosure
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact (Submodule.starProjection_eq_self_iff.mpr hx).symm.trans (hclosure (Set.mem_univ x))
  · right
    have hsub : S ⊆ (W : Set H.Space) := by
      intro x hx
      have hx' : (⟨x, hx⟩ : harishChandraSpace R H.toFrechet) ∈ LinearMap.range T := by
        rw [htop]
        exact Submodule.mem_top
      obtain ⟨y, hy⟩ := hx'
      have hy' : P (y : H.toFrechet.Space) = x := congrArg Subtype.val hy
      rw [← hy']
      exact W.starProjection_apply_mem _
    have hclosure := closure_minimal hsub hW
    rw [hd.closure_eq] at hclosure
    exact Submodule.eq_top_iff'.mpr fun x => hclosure (Set.mem_univ x)

end Langlands.RealReductive
