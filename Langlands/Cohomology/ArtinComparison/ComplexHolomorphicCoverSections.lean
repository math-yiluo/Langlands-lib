import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicCechTopology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSheafSections

/-! # Compatible section families from a finite collection of opens -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.SheafOfModules
open scoped BigOperators

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

variable {Y : Over (Spec (.of ℂ))}
  (F : SheafOfModules.{0} (complexHolomorphicRings Y))

/-- Local generation by sections on `V` implies local generation by their restrictions to
any smaller open `W`. -/
theorem epi_freeToOver_of_generatesLocally {V W : Opens (complexPoints Y)}
    (h : W ≤ V) {r : ℕ} (s : Fin r → F.val.obj (op V))
    (hs : GeneratesLocally (Opens.grothendieckTopology (complexPoints Y)) F.val s) :
    Epi (freeToOver F (fun i => res F (homOfLE h) (s i))) := by
  apply epi_freeToOver F
  intro T f t x hx
  obtain ⟨S, hS, hgen⟩ := hs T (f ≫ homOfLE h) t
  obtain ⟨Z, g, hg, hxZ⟩ := hS x hx
  obtain ⟨a, ha⟩ := hgen Z g hg
  refine ⟨Z, g, hxZ, a, ?_⟩
  simp only [res_res, Category.assoc]
  exact ha.symm

variable {k : ℕ} (V : Fin k → Opens (complexPoints Y))
  (r : Fin k → ℕ) (s : (i : Fin k) → Fin (r i) → F.val.obj (op (V i)))

/-- Use the restrictions to `W` of all families defined on opens that contain `W`. -/
def complexHolomorphicSectionFamilyOfCover : ComplexHolomorphicSectionFamily F where
  Index W := { j : Σ i : Fin k, Fin (r i) // W ≤ V j.1 }
  finiteIndex _ := Fintype.ofFinite _
  sections _ j := res F (homOfLE j.2) (s j.1.1 j.1.2)
  embed h := (Function.Embedding.refl _).subtypeMap fun {_} hw => h.trans hw
  sections_embed h j := (res_res F (homOfLE j.2) (homOfLE h) (s j.1.1 j.1.2)).symm

/-- If one of the families on an open containing `W` spans the sections on `W`, the
coefficient map for the combined family on `W` is surjective. -/
theorem surjective_complexHolomorphicSectionFamilyOfCover {W : Opens (complexPoints Y)}
    (j : Fin k) (h : W ≤ V j)
    (hs : Function.Surjective (fun a : Fin (r j) → (complexHolomorphicRings Y).obj.obj (op W) =>
      ∑ i, a i • res F (homOfLE h) (s j i))) :
    Function.Surjective (complexHolomorphicSectionLinearCombination F
      ((complexHolomorphicSectionFamilyOfCover F V r s).sections W)) := by
  classical
  let G := complexHolomorphicSectionFamilyOfCover F V r s
  let e : Fin (r j) ↪ G.Index W :=
    ⟨fun i => ⟨⟨j, i⟩, h⟩, fun {_ _} he =>
      (Function.Embedding.sigmaMk j).injective (congrArg Subtype.val he)⟩
  intro t
  obtain ⟨a, ha⟩ := hs t
  let b : G.Index W → (complexHolomorphicRings Y).obj.obj (op W) := Function.extend e a 0
  refine ⟨fun i => complexHolomorphicContinuousSectionEquiv Y W (b i), ?_⟩
  let c : G.Index W → F.val.obj (op W) := fun i => b i • G.sections W i
  change (∑ i, c i) = (t : F.val.obj (op W))
  have hsum : (∑ i ∈ Finset.univ.map e, c i) = ∑ i, c i := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hi' : ¬∃ j, e j = i := by simpa [Finset.mem_map] using hi
    dsimp only [c]
    rw [show b i = 0 from Function.extend_apply' a (fun _ : G.Index W => 0) i hi', zero_smul]
  rw [← hsum, Finset.sum_map]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ha
  change b (e i) • res F (homOfLE h) (s j i) = a i • res F (homOfLE h) (s j i)
  rw [show b (e i) = a i from e.injective.extend_apply a 0 i]

end Langlands.Cohomology.ArtinComparison
