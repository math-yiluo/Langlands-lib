import Langlands.Geometry.Building.KPLieLatticePointSeparation
import Langlands.GroupScheme.Rational.GenericLieWeights

/-! # Weight projections on a reduced relative root system -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.ParahoricBuildingData

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- The adjoint weight projection for the apartment torus on the generic Lie
algebra, as a linear map over the valuation ring. -/
def lieWeightProjection (χ : characterLattice P.S) :
    GenericLie 𝒪[F] G →ₗ[𝒪[F]] GenericLie 𝒪[F] G := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  let E := GenericLie.equiv 𝒪[F] G
  let p := weightSpaceProjection P.isMaximalSplitTorus.isSplitSubtorus.1 P.i χ
  exact (E.symm.toLinearMap.comp (p.comp E.toLinearMap)).restrictScalars 𝒪[F]

theorem lieWeightProjection_of_mem {χ : characterLattice P.S} {X : GenericLie 𝒪[F] G}
    (hX : GenericLie.equiv 𝒪[F] G X ∈ weightSpace P.i χ) :
    P.lieWeightProjection χ X = X := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  exact congrArg (GenericLie.equiv 𝒪[F] G).symm
    (weightSpaceProjection_of_mem P.isMaximalSplitTorus.isSplitSubtorus.1 P.i χ hX)

theorem lieWeightProjection_of_mem_ne {χ ψ : characterLattice P.S} {X : GenericLie 𝒪[F] G}
    (hX : GenericLie.equiv 𝒪[F] G X ∈ weightSpace P.i ψ) (hne : ψ ≠ χ) :
    P.lieWeightProjection χ X = 0 := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  exact congrArg (GenericLie.equiv 𝒪[F] G).symm
    (weightSpaceProjection_of_mem_ne P.isMaximalSplitTorus.isSplitSubtorus.1 P.i χ hX hne)

namespace LieFiltrationData

variable {P} (L : P.LieFiltrationData)

theorem mem_weightSpace_of_mem_rootLie {x : P.Apartment} {α : relativeRoots P.i} {t : NNReal}
    (hα : 2 • α.1 ∉ relativeRoots P.i) {X : GenericLie 𝒪[F] G}
    (hX : X ∈ L.rootLie x α t) :
    GenericLie.equiv 𝒪[F] G X ∈ weightSpace P.i α.1 := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have h := (P.mem_rootLieSpace α X).mp (L.rootLie_le_rootLieSpace x α t hX)
  rw [← RelativeRoot.semigroupWeightSpan_cyclicTail_one_conjugation,
    RelativeRoot.semigroupWeightSpan_eq_weightSpace_of_noHigherRoots
      P.isMaximalSplitTorus.isSplitSubtorus.1 P.i (P.relativeRoot_ne_zero α)
      (P.hasNoHigherRoots_of_double_not_mem α hα)] at h
  exact h

/-- At nonnegative depth a sum of distinct root components and a zero
weight component lies in the lattice precisely when each component lies
in the corresponding summand. -/
theorem mem_lieFiltration_iff_components
    (hred : ∀ α : relativeRoots P.i, 2 • α.1 ∉ relativeRoots P.i)
    {J : Type v} [Fintype J] {a : J → relativeRoots P.i} (ha : Function.Injective a)
    {Z : GenericLie 𝒪[F] G} {X : J → GenericLie 𝒪[F] G}
    (hZ : GenericLie.equiv 𝒪[F] G Z ∈ weightSpace P.i 0)
    (hX : ∀ j, GenericLie.equiv 𝒪[F] G (X j) ∈ weightSpace P.i (a j).1)
    (x : P.Apartment) (t : NNReal) :
    Z + ∑ j, X j ∈ L.lieFiltration x t ↔
      Z ∈ L.centralizerLieImage t ∧ ∀ j, X j ∈ L.rootLie x (a j) t := by
  classical
  constructor
  · intro h
    rw [L.lieFiltration_eq_sup_rootLie] at h
    obtain ⟨Y, hY, W, hW, he⟩ := Submodule.mem_sup.mp h
    have hY0 : GenericLie.equiv 𝒪[F] G Y ∈ weightSpace P.i 0 := by
      obtain ⟨z, -, rfl⟩ := Submodule.mem_map.mp hY
      exact MoyPrasadIsomorphism.equiv_map_centralizer_mem_weightSpace_zero _
    constructor
    · have hW0 : P.lieWeightProjection 0 W = 0 := by
        suffices (⨆ α : relativeRoots P.i, L.rootLie x α t) ≤
            LinearMap.ker (P.lieWeightProjection 0) from this hW
        refine iSup_le fun α V hV => ?_
        exact P.lieWeightProjection_of_mem_ne (L.mem_weightSpace_of_mem_rootLie (hred α) hV)
          (P.relativeRoot_ne_zero α)
      have h' := congrArg (P.lieWeightProjection 0) he
      rw [map_add, map_add, map_sum, P.lieWeightProjection_of_mem hY0, hW0,
        P.lieWeightProjection_of_mem hZ, Finset.sum_eq_zero (fun j _ =>
          P.lieWeightProjection_of_mem_ne (hX j) (P.relativeRoot_ne_zero (a j))),
        add_zero, add_zero] at h'
      exact h' ▸ hY
    · intro j
      have hj : P.lieWeightProjection (a j).1 W ∈ L.rootLie x (a j) t := by
        suffices (⨆ α : relativeRoots P.i, L.rootLie x α t) ≤
            (L.rootLie x (a j) t).comap (P.lieWeightProjection (a j).1) from this hW
        refine iSup_le fun α V hV => ?_
        rw [Submodule.mem_comap]
        have hα := L.mem_weightSpace_of_mem_rootLie (hred α) hV
        by_cases heq : α = a j
        · subst α
          rwa [P.lieWeightProjection_of_mem hα]
        · rw [P.lieWeightProjection_of_mem_ne hα (mt Subtype.ext heq)]
          exact zero_mem _
      have h' := congrArg (P.lieWeightProjection (a j).1) he
      have hn := (P.relativeRoot_ne_zero (a j)).symm
      rw [map_add, map_add, map_sum, P.lieWeightProjection_of_mem_ne hY0 hn,
        P.lieWeightProjection_of_mem_ne hZ hn, zero_add, zero_add,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hne =>
          P.lieWeightProjection_of_mem_ne (hX k) (fun e => hne (ha (Subtype.ext e)))),
        P.lieWeightProjection_of_mem (hX j)] at h'
      exact h' ▸ hj
  · rintro ⟨hz, hx⟩
    exact add_mem (L.centralizerLieImage_le_lieFiltration x t hz)
      (Submodule.sum_mem _ (fun j _ => L.rootLie_le_lieFiltration x (a j) t (hx j)))

/-- Test the real-depth lattice using just the generator of the power of
the maximal ideal occurring in its definition. -/
theorem mem_lieFiltrationReal_iff_pow_smul {π : 𝒪[F]} (hπ : Irreducible π)
    (x : P.Apartment) (r : ℝ) (Y : GenericLie 𝒪[F] G) :
    Y ∈ L.lieFiltrationReal x r ↔
      (π ^ indexShift r) • Y ∈ L.lieFiltration x (shiftedIndex r) := by
  rw [L.mem_lieFiltrationReal, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.span_singleton_pow]
  refine ⟨fun h => h _ (Ideal.subset_span (Set.mem_singleton _)), ?_⟩
  intro h a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [mul_smul]
  exact Submodule.smul_mem _ _ h

/-- Test real-depth membership componentwise after a common shift by a
uniformizer power. No periodicity assumption on the input data is required. -/
theorem mem_lieFiltrationReal_iff_components
    (hred : ∀ α : relativeRoots P.i, 2 • α.1 ∉ relativeRoots P.i)
    {J : Type v} [Fintype J] {a : J → relativeRoots P.i} (ha : Function.Injective a)
    {Z : GenericLie 𝒪[F] G} {X : J → GenericLie 𝒪[F] G}
    (hZ : GenericLie.equiv 𝒪[F] G Z ∈ weightSpace P.i 0)
    (hX : ∀ j, GenericLie.equiv 𝒪[F] G (X j) ∈ weightSpace P.i (a j).1)
    {π : 𝒪[F]} (hπ : Irreducible π) (x : P.Apartment) (r : ℝ) :
    Z + ∑ j, X j ∈ L.lieFiltrationReal x r ↔
      (π ^ indexShift r) • Z ∈ L.centralizerLieImage (shiftedIndex r) ∧
        ∀ j, (π ^ indexShift r) • X j ∈ L.rootLie x (a j) (shiftedIndex r) := by
  rw [L.mem_lieFiltrationReal_iff_pow_smul hπ, smul_add, Finset.smul_sum]
  refine L.mem_lieFiltration_iff_components hred ha ?_ ?_ _ _
  · rw [GenericLie.smul_def, map_smul]
    exact Submodule.smul_mem _ _ hZ
  · intro j
    rw [GenericLie.smul_def, map_smul]
    exact Submodule.smul_mem _ _ (hX j)

end LieFiltrationData
end Langlands.Geometry.Building.ParahoricBuildingData
