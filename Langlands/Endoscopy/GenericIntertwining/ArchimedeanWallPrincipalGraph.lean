import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationProof
import Langlands.Representation.RealReductive.CasimirMultiplierTrace
import Langlands.Representation.RealReductive.HarishChandraIntertwinerClosure
import Langlands.Representation.RealReductive.InductionBasicProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # Closed graphs for the coefficient of a refined wall -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {π : HilbertRepresentation.{v,b} G}

/-- A closed invariant graph with injective projections whose domain contains the
compact-finite vectors. No boundedness of the associated map is required. -/
structure PrincipalGraph (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,b} G)
    (τ : HilbertRepresentation.{v,d} G) where
  space : Submodule ℂ (π.Space × τ.Space)
  closed : IsClosed (space : Set (π.Space × τ.Space))
  stable : ∀ g : G, ∀ x y, (x, y) ∈ space → (π.action g x, τ.action g y) ∈ space
  left : ∀ x, (x, 0) ∈ space → x = 0
  right : ∀ y, (0, y) ∈ space → y = 0
  dom : ∀ x ∈ kFiniteVectors π.toFrechet.linearRepresentation R.maximalCompact,
    ∃ y, (x, y) ∈ space

namespace PrincipalGraph

private theorem zero_of_finite (ha : IsAdmissibleLC π.toFrechet.action R.maximalCompact)
    (U : Submodule ℂ π.Space) (hc : IsClosed (U : Set π.Space))
    (hg : ∀ g : G, ∀ x ∈ U, π.action g x ∈ U)
    (hf : ∀ x : harishChandraSpace R π.toFrechet, x.val ∈ U → x.val = 0) :
    ∀ x ∈ U, x = 0 := by
  have h : U.comap (harishChandraSpace R π.toFrechet).subtype = ⊥ := by
    exact eq_bot_iff.mpr fun x hx => show x = 0 from Subtype.ext (hf x hx)
  have he := topologicalClosure_map_comap_harishChandraSpace ha U hc hg
  rw [h, Submodule.map_bot, isClosed_singleton.submodule_topologicalClosure_eq (s := ⊥)] at he
  rw [← he]
  exact fun _ hx => hx

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 800000 in
/-- A monomorphism of Harish-Chandra modules gives a closed graph on the Hilbert spaces. -/
theorem ofModule {τ : HilbertRepresentation.{v,b} G} (ha : IsAdmissibleLC π.toFrechet.action R.maximalCompact)
    (hb : IsAdmissibleLC τ.toFrechet.action R.maximalCompact)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
    {σ : Representation ℂ R.maximalCompact (harishChandraSpace R τ.toFrechet)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
    {dτ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R τ.toFrechet)}
    (hπ : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hτ : IsHarishChandraModuleOf R τ.toFrechet σ dτ)
    (f : harishChandraSpace R π.toFrechet →ₗ[ℂ] harishChandraSpace R τ.toFrechet)
    (hk : ∀ k x, f (ρ k x) = σ k (f x)) (hl : ∀ X x, f (dπ X x) = dτ X (f x))
    (hi : Function.Injective f) : Nonempty (PrincipalGraph R π τ) := by
  let W : Submodule ℂ (π.Space × τ.Space) := harishChandraGraphClosure ha hb f
  have hc : IsClosed (W : Set (π.Space × τ.Space)) := by
    unfold W harishChandraGraphClosure
    exact isClosed_closure
  have hg (g : G) (x y) (h : (x,y) ∈ W) : (π.action g x, τ.action g y) ∈ W :=
    harishChandraGraphClosure_invariant ha hb f hπ hτ hk hl g _ h
  have hm := mem_harishChandraGraphClosure_iff ha hb f hπ hτ hk
  refine ⟨W, hc, hg, ?_, ?_, ?_⟩
  · apply zero_of_finite ha (W.comap (LinearMap.inl ℂ π.Space τ.Space))
      (hc.preimage (continuous_id.prodMk continuous_const))
    · intro g x hx
      change (π.action g x, 0) ∈ W
      simpa only [map_zero] using hg g x 0 hx
    · intro x hx
      exact congrArg Subtype.val (hi (((hm x 0).mp hx).symm.trans (map_zero f).symm))
  · apply zero_of_finite hb (W.comap (LinearMap.inr ℂ π.Space τ.Space))
      (hc.preimage (continuous_const.prodMk continuous_id))
    · intro g y hy
      change (0, τ.action g y) ∈ W
      simpa only [map_zero] using hg g 0 y hy
    · intro y hy
      exact congrArg Subtype.val (((hm 0 y).mp hy).trans (map_zero f))
  · rw [← harishChandraSpace_eq_kFiniteVectors R π.toFrechet ha]
    intro x hx
    exact ⟨_, (hm ⟨x, hx⟩ (f ⟨x, hx⟩)).mpr rfl⟩

set_option maxHeartbeats 800000 in
/-- Embed an irreducible unitary coefficient in a fixed minimal principal series
picture of an inner-type group, allowing the graph to have a proper domain. -/
theorem exists_minimal {π : HilbertRepresentation.{v,max v b} G} (P : ParabolicPair R) (hR : R.IsInnerType) (hp : P.IsMinimal)
    (hi : π.IsIrreducible) (hu : π.IsUnitary) :
    ∃ d : MinimalPrincipalSeriesData.{u,v,b} P,
      Nonempty (PrincipalGraph R π (P.normalizedInduction d.inducing d.exponent)) := by
  have ha : IsAdmissibleLC π.toFrechet.action R.maximalCompact :=
    R.isAdmissible_of_isIrreducible_isUnitary π hi hu
  have hc := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let X := GKModule.ofRepresentation π.toFrechet _ _ hc
  have hx : X.IsIrreducible :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule ha hc).mp hi
  obtain ⟨χ, hχ⟩ := exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible R hR hc hx ha
  obtain ⟨D, Y, f, hf, hinj⟩ :=
    algebraicMinimalPrincipalSeriesSubrepresentation.{u,v,max v b,b} 𝔸 G R hR P hp X hx χ hχ
  obtain ⟨_, hb⟩ := (inductionBasicStatement 𝔸 G R P hR).2.2 D.inducing D.unitary D.irreducible
  exact ⟨D, ofModule ha (hb D.exponent).1 hc Y.isHarishChandraModule f hf.1 hf.2 hinj⟩

end PrincipalGraph
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
