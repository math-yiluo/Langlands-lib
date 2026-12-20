import Langlands.TraceFormula.TwistedDiscrete.SelectionFixedVectors
import Langlands.Shimura.LevelHeckeAlgebra

/-! # Selection by the full Hecke algebra outside a finite set

Mœglin–Waldspurger X.5.1, pp. 1205–1206. The coset convolution algebra uses
mass one on the level. The isotypic parts belong to the canonical discrete
spectrum, including its residual summands.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula.TwistedDiscrete

section Hecke

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open Classical in
/-- Values of the outside character on characteristic functions of double cosets.
The extension off the outside group is unused by `HasSphericalCharacter`. -/
def awayHeckeValue (A : Subgroup G) (K : CompactOpenLevel A)
    (χ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ) (g : G) : ℂ :=
  if h : g ∈ A then χ (doubleCoset K ⟨g, h⟩) else 0

/-- The whole outside Hecke algebra acts through `χ` on the fixed vectors in `W`. -/
def HasAwayHeckeCharacter {H : Type*} [AddCommGroup H] [Module ℂ H]
    (ρ : Representation ℂ G H) (A : Subgroup G) (K : CompactOpenLevel A)
    (χ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ) (W : Submodule ℂ H) : Prop :=
  ∀ v : fixedVectors (ρ.comp A.subtype) K.subgroup, (v : H) ∈ W →
    ∀ a : LevelHeckeAlgebra ℂ K.subgroup, a • v = χ a • v

end Hecke

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open scoped _root_.CategoryTheory.MonObj Manifold ContDiff

/-- MW X.5.1 selection for the class `M = G` on the canonical automorphic quotient.
The finite places in `V` supplement all infinite places. -/
def SelectionAgreementStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (K : CompactOpenLevel (awayPoints F G V)),
    K.subgroup.map (awayPoints F G V).subtype = CanonicalSelectedTrace.outside (G := G) L V →
    ∀ (χ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ)
      (E : isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
        (norm_canonicalL2RightAction hG)),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    let ρ := canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG
    E ∈ levelSelectedParts hG hsmooth ν L V (awayHeckeValue (awayPoints F G V) K χ) ↔
      ∃ W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)),
        IsIrreducibleSubrepresentation ρ W ∧
        (∃ v ∈ W, v ≠ 0 ∧ ∀ k ∈ CanonicalSelectedTrace.outside (G := G) L V, ρ k v = v) ∧
        HasInfinitesimalCharacter 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
          ρ (norm_canonicalL2RightAction hG) (ofInfinite F G).toMonoidHom ν W ∧
        HasAwayHeckeCharacter ρ (awayPoints F G V) K χ W ∧
        isotypicPart ρ (norm_canonicalL2RightAction hG) W = E

end Langlands.Stabilization.Spectral
