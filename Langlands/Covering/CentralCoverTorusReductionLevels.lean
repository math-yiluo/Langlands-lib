import Langlands.Covering.CentralCoverPerCoveringStatements
import Langlands.Covering.CentralCoverSeparatedFiniteLevel

/-! # Smooth torus sections lie in fixed-level spaces

Every smooth section induced from a torus character has a finite level inside the
maximal compact subgroup and is annihilated by an ideal of finite codimension of the
archimedean enveloping center. Per-section properties of the fixed-level spaces therefore
pass to the torus spaces.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
  Langlands.Automorphic.GroupSchemeFunctions

section Levels

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}
  {P : GroupScheme (Spec (CommRingCat.of F))} {p : P ⟶ G}
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)}
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N))

/-- A smooth automorphic function lies in a fixed-level space whose level is contained in
the preimage of a maximal compact subgroup and is normalized by every element of the covering
with trivial finite projection, in particular by the preimage of the archimedean compact. -/
theorem exists_stableLevel_of_isCoverSmoothAutomorphicFunctionOn
    (hπ : IsFiniteCentralCovering π)
    (hG : IsConnectedReductive G) (hmax : IsMaximalCompactSubgroup F G K)
    (Γ : Subgroup E) {φ : E → ℂ}
    (hφ : IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho π Γ φ) :
    ∃ (L : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
      IsFiniteLevelSubgroup π L ∧ L ≤ K.comap π ∧
      Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) ∧
      φ ∈ coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ L J ∧
      ∀ t : E, finite F G (π t) = 1 → ∀ l ∈ L, t⁻¹ * l * t ∈ L := by
  have : LocallyOfFiniteType G.X.hom := by
    have := hsmooth.smooth
    infer_instance
  obtain ⟨L₀, hL₀, hφL₀⟩ := hφ.2.1.2.2
  obtain ⟨J, hJ, hφJ⟩ := hφ.2.2.1
  obtain ⟨L, hL, -, hLL₀, hLK, -, hnorm⟩ := coverSeparatedFiniteLevel hπ K hmax hG L₀ hL₀
  refine ⟨L, J, hL, hLK, hJ, ⟨hφ, fun x hx e => hφL₀ x (hLL₀ hx) e, hφJ⟩, fun t ht l hl => ?_⟩
  exact hnorm t ⟨1, L.one_mem, by simp [ht]⟩ l hl

/-- A smooth automorphic function lies in a fixed-level space whose level is contained in
the preimage of a maximal compact subgroup. -/
theorem exists_level_of_isCoverSmoothAutomorphicFunctionOn (hπ : IsFiniteCentralCovering π)
    (hG : IsConnectedReductive G) (hmax : IsMaximalCompactSubgroup F G K)
    (Γ : Subgroup E) {φ : E → ℂ}
    (hφ : IsCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho π Γ φ) :
    ∃ (L : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
      IsFiniteLevelSubgroup π L ∧ L ≤ K.comap π ∧
      Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) ∧
      φ ∈ coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ L J := by
  obtain ⟨L, J, hL, hLK, hJ, hφ, -⟩ :=
    exists_stableLevel_of_isCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho hπ hG hmax Γ hφ
  exact ⟨L, J, hL, hLK, hJ, hφ⟩

/-- A smooth torus section lies in a fixed-level space whose level is contained in the
preimage of a maximal compact subgroup. -/
theorem exists_level_of_mem_coverSmoothTorusSections (hπ : IsFiniteCentralCovering π)
    (hG : IsConnectedReductive G) (hK : IsIwasawaCompact p K)
    (hmax : IsMaximalCompactSubgroup F G K) (Γ H : Subgroup E) (χ : H →* ℂˣ) {φ : E → ℂ}
    (hφ : φ ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ) :
    ∃ (L : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)),
      IsFiniteLevelSubgroup π L ∧ L ≤ K.comap π ∧
      Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ J.restrictScalars ℂ) ∧
      φ ∈ coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ L J :=
  exists_level_of_isCoverSmoothAutomorphicFunctionOn hsmooth hcalc rho hπ hG hmax Γ hφ.1

end Levels

section Singularities

variable {F : Type u} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp) {E : Type v}

/-- Root-hyperplane singularities are a property of each section separately. -/
theorem CoverSmoothRootHyperplaneSingularitiesFor.of_forall_mem {S : Set (E → ℂ)}
    {original : (E → ℂ) → ComplexCharacterParameter F P → E → ℂ}
    (h : ∀ φ ∈ S, ∃ S' : Set (E → ℂ), φ ∈ S' ∧
      CoverSmoothRootHyperplaneSingularitiesFor r hA hT S' original) :
    CoverSmoothRootHyperplaneSingularitiesFor r hA hT S original := by
  intro φ hφ
  obtain ⟨S', hφS', hS'⟩ := h φ hφ
  exact hS' φ hφS'

end Singularities

end Langlands.Covering.CentralCover
