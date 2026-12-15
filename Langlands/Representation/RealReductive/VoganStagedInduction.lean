import Langlands.Representation.RealReductive.VoganPrincipalSeriesDecomposition
import Langlands.Representation.RealReductive.FullLeviRefinement
import Langlands.Representation.RealReductive.HilbertRepresentationTransport

/-! # Staged normalized induction and the resulting Harish-Chandra modules -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean.HarishChandraPair
open private uliftInnerProductSpace from Langlands.Representation.RealReductive.HilbertRepresentationTransport

universe u v w z t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair

variable (P : ParabolicPair R) (ν : P.ComplexDual)

theorem isNormalizedInduction_of_coeffEquiv
    {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
    {τ : HilbertRepresentation.{v,z} P.zeroLeviSubgroup}
    (e : σ.Space ≃ₗᵢ[ℂ] τ.Space) (he : ∀ m x, e (σ.action m x) = τ.action m (e x)) :
    P.IsNormalizedInduction τ ν (P.normalizedInduction σ ν) := by
  let E := P.normalizedInductionCoeffEquiv ν e he
  refine ⟨E, fun g F => ?_⟩
  exact (P.normalizedInductionCoeffEquiv_intertwines ν e he g
    (E.symm (P.normalizedInductionEmbed τ ν F))).trans
    ((congrArg (P.normalizedInductionRep τ ν g) (E.apply_symm_apply _)).trans
      (P.normalizedInduction_action_embed τ ν g F))

theorem isNormalizedInduction_normalizedInduction
    (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) :
    P.IsNormalizedInduction σ ν (P.normalizedInduction σ ν) :=
  ⟨LinearIsometryEquiv.refl ℂ _, P.normalizedInduction_action_embed σ ν⟩

/-- Inducing an orthogonal sum gives a direct sum on the Harish-Chandra module
of any isometrically equivalent realization. -/
theorem isPairModuleDirectSum_induced {ι : Type t} [Fintype ι]
    {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
    (pieces : ι → HilbertRepresentation.{v,z} P.zeroLeviSubgroup)
    (h : σ.IsOrthogonalSumOf pieces) {π : HilbertRepresentation.{v,max v w} G}
    (E : π.Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space)
    (hE : ∀ g x, E (π.action g x) = (P.normalizedInduction σ ν).action g (E x)) :
    IsPairModuleDirectSum (hilbertPairModule R π)
      (fun i => hilbertPairModule R (P.normalizedInduction (pieces i) ν)) := by
  obtain ⟨k, hk, hkorth, hksum⟩ := h
  obtain ⟨j, hj, ho, hs⟩ := P.normalizedInduction_orthogonalSum ν (σ := σ) pieces k
    (fun i => (hk i).2) hkorth hksum
  let e (i : ι) := E.symm.toLinearIsometry.comp (j i)
  refine isPairModuleDirectSum_of_orthogonal R (π := π)
    (τ := fun i => P.normalizedInduction (pieces i) ν) e (fun i g x => ?_)
    (fun i a hia x y => ?_) (top_unique ?_)
  · apply E.injective
    change E (E.symm (j i _)) = E (π.action g (E.symm (j i x)))
    rw [E.apply_symm_apply, hE, E.apply_symm_apply]
    exact hj i g x
  · exact (E.symm.inner_map_map _ _).trans (ho i a hia x y)
  · intro y _
    obtain ⟨x, hx⟩ := hs (E y)
    have he : ∑ i, e i (x i) = y := by
      change ∑ i, E.symm (j i (x i)) = y
      rw [← map_sum]
      exact (congrArg E.symm hx).trans (E.symm_apply_apply y)
    rw [← he]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨x i, rfl⟩

end ParabolicPair

/-- Outer normalized induction on an individual inner summand. -/
def VoganUnitaryStage.outerSeries {P : ParabolicPair R} {ν : P.ComplexDual}
    (D : VoganUnitaryStage P ν) (σ : HilbertRepresentation.{v,w} D.outer.zeroLeviSubgroup) :
    HilbertRepresentation.{v,max v w} G :=
  D.outer.normalizedInduction σ D.outerExponent

namespace ParabolicPair

variable (P : ParabolicPair R) (ν : P.ComplexDual)
  (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0)

local notation "D" => P.unitaryStageOfNonpositive ν hn
local notation "B" => P.negRealParabolic ν

set_option maxHeartbeats 1000000 in
theorem isStagedInductionDecomposition_of_orthogonal {ι : Type t} [Fintype ι]
    {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
    {σ : HilbertRepresentation.{v,max u v w z} P.zeroLeviSubgroup}
    (e : σ.Space ≃ₗᵢ[ℂ] δ.Space) (he : ∀ m x, e (σ.action m x) = δ.action m (e x))
    (pieces : ι → HilbertRepresentation.{v,max u v w z} (D).outer.zeroLeviSubgroup)
    (hu : ((D).innerSeries σ).IsUnitary) (hs : ((D).innerSeries σ).IsOrthogonalSumOf pieces) :
    P.IsStagedInductionDecomposition δ ν (hilbertPairModule R (P.normalizedInduction σ ν))
      (fun i => hilbertPairModule R ((D).outerSeries (pieces i))) := by
  let π := P.normalizedInduction σ ν
  let I := (D).innerSeries σ
  let J := (D).outerSeries I
  have hE : ∃ E : π.Space ≃ₗᵢ[ℂ] J.Space, ∀ g x, E (π.action g x) = J.action g (E x) :=
    (B).exists_zeroLeviParabolicInductionEquivalence P (P.negRealParabolic_spec ν).1 σ ν
      (P.negRealParabolic_closed ν hn)
  obtain ⟨E, hE⟩ := hE
  refine ⟨D, π, I, J, pieces, fun i => (D).outerSeries (pieces i),
    P.unitaryStageOfNonpositive_imaginary ν hn,
    P.isNormalizedInduction_of_coeffEquiv ν e he,
    isHarishChandraModel_hilbertPairModule R π, ?_, hu, hs,
    (D).outer.isNormalizedInduction_normalizedInduction (D).outerExponent I,
    ⟨E.toContinuousLinearEquiv, hE⟩, fun i => ⟨
      (D).outer.isNormalizedInduction_normalizedInduction (D).outerExponent (pieces i),
      isHarishChandraModel_hilbertPairModule R _⟩,
    (D).outer.isPairModuleDirectSum_induced (D).outerExponent pieces hs (π := π) E hE⟩
  exact (D).inner.isNormalizedInduction_of_coeffEquiv (D).innerExponent
    (σ := (D).inducingRepresentation σ) (τ := (D).inducingRepresentation δ) e
    (fun m => he ((D).zeroLeviInclusion m))

end ParabolicPair

omit [IsTopologicalGroup G] in
theorem HilbertRepresentation.IsIrreducible.of_linearIsometryEquiv
    {π : HilbertRepresentation.{v,w} G} {τ : HilbertRepresentation.{v,z} G}
    (e : π.Space ≃ₗᵢ[ℂ] τ.Space) (he : ∀ g x, e (π.action g x) = τ.action g (e x))
    (hi : π.IsIrreducible) : τ.IsIrreducible := by
  let := hi.1
  refine ⟨e.injective.nontrivial, fun W hW hinv => ?_⟩
  let V := W.comap e.toLinearEquiv.toLinearMap
  have hv : IsClosed (V : Set π.Space) := hW.preimage e.continuous
  have hvi : ∀ g, ∀ x ∈ V, π.action g x ∈ V := by
    intro g x hx
    change e (π.action g x) ∈ W
    rw [he]
    exact hinv g _ hx
  rcases hi.2 V hv hvi with h | h
  · left
    apply bot_unique
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∈ V := hy
    rw [h, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  · right
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := e.surjective y
    change x ∈ V
    rw [h]
    exact Submodule.mem_top

/-- The direct and staged Harish-Chandra modules can be taken in any common
universe containing the algebra, group, and coefficient universes. -/
theorem ParabolicPair.exists_isStagedInductionDecomposition (P : ParabolicPair R)
    (δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (hn : ∀ α ∈ P.positiveRoots, ∀ H, P.IsTraceDual α H → (ν H).re ≤ 0)
    (hR : R.IsInnerType) (hi : δ.IsIrreducible) (hu : δ.IsUnitary) :
    ∃ (n : ℕ) (W : ModuleRep.{v,u,max u v w z} R.harishChandraPair)
      (pieces : Fin n → ModuleRep.{v,u,max u v w z} R.harishChandraPair),
      P.IsStagedInductionDecomposition δ ν W pieces := by
  let := uliftInnerProductSpace.{w, max u v z} δ.Space
  let L : δ.Space ≃ₗᵢ[ℂ] ULift.{max u v z} δ.Space := (LinearIsometryEquiv.ulift ℂ δ.Space).symm
  let σ := δ.transport L
  have hi' : σ.IsIrreducible := HilbertRepresentation.IsIrreducible.of_linearIsometryEquiv
    (δ.transportEquiv L) (δ.transportEquiv_intertwines L) hi
  obtain ⟨hI, n, pieces, hpieces⟩ :=
    P.unitaryStageOfNonpositive_decomposition ν hn σ hR hi' (hu.transport L)
  exact ⟨n, _, _, P.isStagedInductionDecomposition_of_orthogonal ν hn
    (δ := δ) (σ := σ) (δ.transportEquiv L).symm (δ.transportEquiv_symm_intertwines L)
    pieces hI hpieces⟩

end Langlands.RealReductive
