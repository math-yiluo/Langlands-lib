import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGraphPicture
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCommonEmbedding

/-! # A common graph for a same-Levi comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean WeylLift Wall
open Langlands.Analysis Langlands.CompactRepresentativeWeights _root_.MeasureTheory

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {α : A.ComplexDual}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

local notation "K" => R.maximalCompact

set_option maxHeartbeats 1600000

/-- Two compatible families of compact-finite lifts with common bounded functionals
for their Levi moments. -/
structure GraphComparison (w : WeylLift P Q) (W : WeylLift (P.refinement A) (Q.refinement B))
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup) (α : A.ComplexDual) where
  source : ∀ x, FiniteLift σ (P.refinementCoefficient A τ) x (P.parabolicRefinementParameter A α x)
  target : ∀ x, FiniteLift (w.act σ) (W.act (P.refinementCoefficient A τ)) (w.parameter x)
    (W.parameter (P.parabolicRefinementParameter A α x))
  source_flat : ∀ x y, ∀ F ∈ kFiniteVectors (Ind P σ x) K,
    (source y).lift (flatTransport σ x y F) =
      flatTransport (P.refinementCoefficient A τ) _ _ ((source x).lift F)
  target_flat : ∀ x y, ∀ F ∈ kFiniteVectors (Ind Q (w.act σ) (w.parameter x)) K,
    (target y).lift (flatTransport (w.act σ) _ _ F) =
      flatTransport (W.act (P.refinementCoefficient A τ)) _ _ ((target x).lift F)
  averages : ∀ x, Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact →
    ∀ F ∈ kFiniteVectors (Ind P σ x) K,
    ∀ H ∈ kFiniteVectors (Ind Q (w.act σ) (w.parameter x)) K,
    ∀ (d : τ.Space →L[ℂ] ℂ) (t : C(Q.zeroLevi.maximalCompact, ℂ)), IsLeftFinite t →
    ∃ L : σ.Space →L[ℂ] ℂ,
    (∀ g : G, (∫ k : Q.zeroLevi.maximalCompact,
      t k * d (((source x).lift F).val (g * (w.levi k.val⁻¹ : G))) ∂Q.zeroLevi.maximalCompactHaar) =
        L (F.val g)) ∧
    (∀ g : G, (∫ k : Q.zeroLevi.maximalCompact,
      t k * d (((target x).lift H).val (g * (k.val⁻¹ : G))) ∂Q.zeroLevi.maximalCompactHaar) =
        L (H.val g))

namespace RefinementComparison

open private equal_split change change_eq changedLift refinedLift from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCommonEmbedding

private theorem changedComparison (h : P.splitPart = Q.splitPart)
    (a : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ α))
    (hu : τ.IsUnitary) (hi : τ.IsIrreducible) :
    Nonempty (GraphComparison (changedLift h) (refinedLift h A) σ τ α) := by
  let b : PrincipalGraph (change h).zeroLevi ((changedLift h).act σ) (A.normalizedInduction τ α) := a
  refine ⟨{ source := a.picture hu hi
            target := fun x => b.picture (P := change h) (A := A) hu hi ((changedLift h).parameter x)
            source_flat := fun _ y _ hF => a.picture_flat hu hi y hF
            target_flat := fun _ y _ hF => b.picture_flat (P := change h) (A := A) hu hi
              ((changedLift h).parameter y) hF
            averages := ?_ }⟩
  intro x hadm F hF H hH d t ht
  refine ⟨a.moment hadm t ht d, a.moment_apply hadm t ht d hu (a.picture_relates hu hi hF), ?_⟩
  exact b.moment_apply (P := change h) (A := A) hadm t ht d hu
    (b.picture_relates (P := change h) (A := A) hu hi hH)

private theorem common_aux {Q' : ParabolicPair R} {w' : WeylLift P Q'}
    (hQ : Q' = Q) (he : w'.rep = w.rep) {B' : ParabolicPair Q'.zeroLevi}
    {W' : WeylLift (P.refinement A) (Q'.refinement B')} (hr : W'.rep = w'.rep)
    (hinner : R.ad w'.rep⁻¹ (B'.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (c : Nonempty (GraphComparison w' W' σ τ α)) :
    ∃ (B : ParabolicPair Q.zeroLevi) (W : WeylLift (P.refinement A) (Q.refinement B)),
      W.rep = w.rep ∧ R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸) ∧
      Nonempty (GraphComparison w W σ τ α) := by
  subst Q'
  have hh := eq_of_rep he
  subst w'
  exact ⟨B', W', hr, hinner, c⟩

/-- For the identity representative one principal graph supplies both lifts. -/
theorem commonGraph (hw : w.rep = 1)
    (a : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ α))
    (hu : τ.IsUnitary) (hi : τ.IsIrreducible) :
    ∃ (B : ParabolicPair Q.zeroLevi) (W : WeylLift (P.refinement A) (Q.refinement B)),
      W.rep = w.rep ∧ R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸) ∧
      Nonempty (GraphComparison w W σ τ α) := by
  have h := equal_split hw
  refine common_aux (w' := changedLift h) (W' := refinedLift h A) (change_eq h) hw.symm rfl ?_ (changedComparison h a hu hi)
  change R.ad (1 : G)⁻¹ (A.regularElement : 𝔸) = _
  rw [inv_one, R.ad_one]

end RefinementComparison
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
