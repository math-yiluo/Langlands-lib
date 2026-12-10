import Langlands.Covering.CentralCoverTorusEisensteinAssembly
import Langlands.Covering.CentralCoverTorusCenterFinite
import Langlands.Covering.CentralCoverTorusReductionLevels

/-! # The split torus part of the smooth Eisenstein statement for one covering

On a finite central covering with a rational lift, the fixed-level part of the smooth Eisenstein
statement and one domain of holomorphy for the compact-finite torus sections give the split
torus part of the smooth Eisenstein statement (`coverSmoothEisensteinSeriesTorusFor`).

Every smooth torus section lies in a space of sections of one finite level annihilated by one
ideal of finite codimension (`exists_level_of_mem_coverSmoothTorusSections`), so the fixed-level
part gives it a continuation with its own domain of holomorphy. The common-domain continuation
`exists_coverTorusEisensteinContinuation` has values in spaces of uniform moderate growth on
`D`, center-finite on a set open and dense in coordinates; center-finiteness at every point of
`D` follows from `forall_isCenterFinite_of_frechetGerms`. Root-hyperplane singularities are a
property of each section separately.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

section Values

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}
  {d : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))
  (σ : AdelicGroupPoints.rationalSubgroup F G →* E) (hN : 0 < N)
  (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

omit [IsTopologicalGroup E] in
/-- An element of a space of uniform moderate growth has moderate growth. -/
theorem UniformGrowthFrechetSpace.hasModerateGrowth_toFun
    (w : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) :
    HasModerateGrowth rho π (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L w) := by
  obtain ⟨h, hh, hbound⟩ := (w : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.2.2.2
  obtain ⟨C, hC⟩ := hbound 1
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right C 1), R, fun e => ?_⟩
  have h1 := hC e
  rw [map_one, Module.End.one_apply, (hh e).apply_one] at h1
  have hnn : 0 ≤ RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R :=
    Real.rpow_nonneg (RepresentationGrowth.adelicSourceNorm_pos F G rho hN (π e)).le R
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hnn)

omit [IsTopologicalGroup E] in
/-- A center-finite element of a space of uniform moderate growth of finite level is a smooth
automorphic function for the rational lift. -/
theorem UniformGrowthFrechetSpace.isCoverSmoothAutomorphicFunctionOn_toFun
    (hL : IsFiniteLevelSubgroup π L)
    (w : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L)
    (hZ : IsCenterFinite hsmooth hcalc π
      (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L w)) :
    IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho π σ.range
      (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L w) :=
  ⟨(w : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L).property.1,
    UniformGrowthFrechetSpace.isSmoothFunction_toFun hcalc rho σ hN hrho R L hL w, hZ,
    UniformGrowthFrechetSpace.hasModerateGrowth_toFun hcalc rho σ hN hrho R L w⟩

end Values

section Torus

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [IsAffine G.X.left]
  (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)

/-- **Split torus part of the smooth Eisenstein statement for one covering.** The fixed-level
part and one domain of holomorphy for the compact-finite torus sections give smooth Eisenstein
continuation with one domain for all smooth torus sections, and root-hyperplane
singularities. -/
theorem coverSmoothEisensteinSeriesTorusFor (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) (hfixed : CoverSmoothEisensteinSeriesFixedLevelFor F G E π σ)
    (hcd : CoverTorusEisensteinCommonDomainStatementFor F G E π σ) :
    CoverSmoothEisensteinSeriesTorusFor F G E π σ := by
  intro P M U A _ _ p _ iU l a r _ _ _ hA hT hG hU jU hjU K hK N d rho hN hrho hsmooth hcalc hmax
    H χ hχ
  have : LocallyOfFiniteType G.X.hom := by
    have := hsmooth.smooth
    infer_instance
  -- Fixed-level continuations of the smooth torus sections.
  have hlevel : ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π
      (parabolicCoverSubgroup σ iU l jU) hK H χ,
      ∃ (L : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
        φ ∈ coverSmoothSectionsAtLevel hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iU l jU) L J ∧
        CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ hK
            (r.IsRegularParameter hA hT)
            (coverSmoothSectionsAtLevel hsmooth hcalc rho π
              (parabolicCoverSubgroup σ iU l jU) L J) ∧
          CoverSmoothRootHyperplaneSingularitiesFor r hA hT
            (coverSmoothSectionsAtLevel hsmooth hcalc rho π
              (parabolicCoverSubgroup σ iU l jU) L J) (eisensteinSeries hK π σ) := by
    intro φ hφ
    obtain ⟨L, J, hL, hLK, hJ, hφLJ⟩ := exists_level_of_mem_coverSmoothTorusSections hsmooth hcalc
      rho hπ hG hK hmax _ H χ hφ
    exact ⟨L, J, hφLJ, hfixed P M U A p iU l a r hA hT hG hU jU hjU K hK rho hN hrho hsmooth hcalc
      hmax L J hL hLK hJ⟩
  have hfix : ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π
      (parabolicCoverSubgroup σ iU l jU) hK H χ,
      ∃ (c₁ : ComplexCharacterParameter F P → E → ℂ) (D₁ : Set (ComplexCharacterParameter F P)),
        IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
          (eisensteinSeries hK π σ φ) c₁ D₁ ∧
        (∀ lam ∈ D₁, IsCenterFinite hsmooth hcalc π (c₁ lam)) ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
            ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
              ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
                let D' : Set W := {s | e s.val ∈ D₁}
                IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                  ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
                    (f s) = c₁ (e s.val) := by
    intro φ hφ
    obtain ⟨L, J, hφLJ, ⟨c, D₁, hc⟩, -⟩ := hlevel φ hφ
    obtain ⟨hcont, hval, hgerm⟩ := hc φ hφLJ
    exact ⟨c φ, D₁, hcont, fun lam hlam => (hval lam hlam).2.2.1, hgerm⟩
  obtain ⟨E', D, hE'⟩ := exists_coverTorusEisensteinContinuation r hA hT hG hU hπ hσ hjU hK hmax
    hsmooth hcalc rho hN hrho H χ hfix (hcd P M U A p iU l a r hA hT hG hU jU hjU K hK rho hN hrho
      hsmooth hcalc hmax H χ hχ)
  refine ⟨⟨E', D, fun φ hφ => ?_⟩,
    CoverSmoothRootHyperplaneSingularitiesFor.of_forall_mem r hA hT fun φ hφ => ?_⟩
  · obtain ⟨hcont, hval, hgerm, D₁, hD₁, hZ₁⟩ := hE' φ hφ
    have : FiniteDimensional ℂ (ComplexCharacterParameter F P) := (hcont.1 1).1
    have hZ := forall_isCenterFinite_of_frechetGerms hcalc rho σ hN hrho hπ hgerm hD₁ hZ₁
    refine ⟨hcont, fun lam hlam => ?_, hgerm⟩
    obtain ⟨R, L, hL, w, hw⟩ := hval lam hlam
    have hZw := hZ lam hlam
    rw [← hw] at hZw ⊢
    exact UniformGrowthFrechetSpace.isCoverSmoothAutomorphicFunctionOn_toFun hcalc rho σ hN hrho R L
      hL w hZw
  · obtain ⟨L, J, hφLJ, -, hsing⟩ := hlevel φ hφ
    exact ⟨_, hφLJ, hsing⟩

end Torus

end Langlands.Covering.CentralCover
