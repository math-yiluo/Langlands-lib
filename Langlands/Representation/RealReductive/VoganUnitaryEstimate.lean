import Langlands.Representation.RealReductive.VoganCompactSymmetric
import Langlands.Representation.RealReductive.VoganCompactEstimate
import Langlands.Representation.RealReductive.CuspidalStagesPairModule
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.Vogan.PrincipalSeries

/-! # Compact types in unitary modules with imaginary parameter on the derived algebra -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.HilbertRepresentation
open Langlands.Algebra.HarishChandra VoganLieResolution
attribute [local instance 100] LieRing.ofAssociativeRing
universe k r u v w z i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {π : HilbertRepresentation.{v,w} G} {τ : HilbertRepresentation.{v,z} G}

/-- A scalar infinitesimal character with a Harish-Chandra parameter
    imaginary on real gradings in the derived algebra. -/
def HasImaginaryParameter (R : RealReductiveGroup A G) (π : HilbertRepresentation.{v,w} G) : Prop :=
  ∃ (H : LieSubalgebra ℂ R.complexLieAlgebra) (ν : Module.Dual ℂ H)
    (ψ : R.envelopingCenter →ₐ[ℂ] ℂ), IsSplitCartan H ∧ IsHarishChandraParameter H ν ψ ∧
      ImaginaryOnDerived ν ∧ HasInfinitesimalCharacterOnHarishChandraModule R π.toFrechet ψ

namespace HasImaginaryParameter

theorem exists_compactType_of_embedding (h : HasImaginaryParameter R π) (hu : π.IsUnitary)
    (T : τ.Space →ₗᵢ[ℂ] π.Space) (ht : ∀ g x, T (τ.action g x) = π.action g (T x))
    (hn : Nontrivial τ.Space) :
    ∃ μ : VoganCompactType.{u,v,0} R, μ.MeetsGradingBound.{k,r} ∧
      μ.OccursIn (hilbertPairModule R τ) := by
  have ht' : τ.IsUnitary := by
    intro g x y
    rw [← T.inner_map_map,ht,ht,hu,T.inner_map_map]
  have : Nontrivial τ.toFrechet.Space := hn
  let _ : Nontrivial (hilbertSubspace R τ) := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro he
    have hc : IsClosed ((⊥ : Submodule ℂ τ.toFrechet.Space) : Set τ.toFrechet.Space) := by
      rw [Submodule.bot_coe]
      exact isClosed_singleton
    have hd := topologicalClosure_harishChandraSpace R τ.toFrechet
    change harishChandraSpace R τ.toFrechet = ⊥ at he
    rw [he,hc.submodule_topologicalClosure_eq] at hd
    exact bot_ne_top hd
  obtain ⟨H,ν,ψ,hH,hν,him,ρ,d,hd,hs⟩ := h
  have hχ : HasSpecifiedInfinitesimalCharacter R (hilbertLie R τ) ψ :=
    hs.of_linearIsometry R (π₁ := τ) (π₂ := π) T ht
      (isHarishChandraModuleOf_harishChandra R τ.toFrechet) hd
  obtain ⟨F⟩ := nonempty_compactFlag R
  obtain ⟨S⟩ := F.exists_symmetricWeightBasis
  let _ := R.hasCentralRadical_complexLieAlgebra
  obtain ⟨D,hD,hst,hb⟩ := SymmetricWeightBasis.exists_gradingBound.{k,r} (S := S) (compactUnitaryForm R ht')
    R.kAlgebra.toSubmodule.injective_subtype F.regular F.bar_mem F.anti
    (hilbertLie_locallyFinite R τ) hH hν him (fun z v => by
      rw [hχ z,Module.algebraMap_end_apply]
      rfl)
  exact exists_compactType_of_gradingBound (hilbertPairModule R τ) hD hst hb

/-- Each irreducible summand has a compact type satisfying the bound. -/
theorem exists_compactType_of_sum (h : HasImaginaryParameter R π) (hu : π.IsUnitary)
    {ι : Type i} [Fintype ι] {parts : ι → HilbertRepresentation.{v,z} G}
    (hs : π.IsOrthogonalSumOf parts) (a : ι) :
    ∃ μ : VoganCompactType.{u,v,0} R, μ.MeetsGradingBound.{k,r} ∧
      μ.OccursIn (hilbertPairModule R (parts a)) := by
  obtain ⟨j,hj,_⟩ := hs
  exact h.exists_compactType_of_embedding hu (j a) (hj a).2 (hj a).1.1

end HasImaginaryParameter
end Langlands.RealReductive.HilbertRepresentation
