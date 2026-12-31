import Langlands.Representation.CuspidalInduction.ThreeRuns
import Langlands.Representation.CuspidalInduction.GenericShift
import Langlands.GroupScheme.Rational.RootSubgroupMultipleInclusion

/-! Real positive intersections lie in a single generic positive span.
Use separation of triples for the integral step. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
    {Z : P.CentralizerFiltration} (A : RootData Z)

theorem subsumed {v w : TranslationSpace P.i}
    (h : ∀ a : relativeRoots P.i, 0 < rootForm P.i a v → 0 < rootForm P.i a w) :
    positive P.i v ≤ positive P.i w :=
  iSup₂_le fun a ha => generator P.i _ w a (h a ha)

theorem part_step (x : P.Apartment) (r : ℝ≥0) (m : cocharacterLattice P.S) :
    part P x r m ≤ positive P.i (step P m) := by
  refine iSup_le fun a => radical_generator (P := P) (a := ⟨a.val,a.property.1⟩) ?_
  rw [step_form (P := P)]
  exact_mod_cast a.property.2

include A in
theorem chamber_cover (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i) :
    ∃ ν : cocharacterLattice P.S,
      (∀ a : relativeRoots P.i, 0 < latticePairing P.S a.val ν →
        0 ≤ rootForm P.i a v) ∧
      positive P.i v ⊓ Z.moyPrasad x r ≤ part P x r ν := by
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ r from zero_le) with e|hr
  · subst r
    rw [Z.moyPrasad_zero]
    obtain ⟨ν,_,hn,inc⟩ := A.in_chamber x v
    exact ⟨ν,hn,inc⟩
  obtain ⟨lam,s⟩ := integral (P := P) v
  obtain ⟨ν,gen,hp,hn⟩ := s.generic
  refine ⟨ν,hn,?_⟩

  apply le_trans (b := positive P.i (step P ν) ⊓ Z.moyPrasad x r)
  · refine inf_le_inf_right _ (subsumed (P := P) ?_)
    intro a ha
    rw [step_form (P := P)]
    exact_mod_cast hp a ha
  refine positive_coordinate (P := P) (step P ν) (image_middle Z r _) (part_step x r ν) ?_
  intro g hg
  change g ∈ (Z.moyPrasad x r : Set (rationalPoints G)) at hg
  rw [A.ex x r hr ν gen] at hg
  obtain ⟨_,⟨a,ha,c,hc,rfl⟩,b,hb,e⟩ := hg
  refine ⟨a,?_,c,hc,b,hb,e⟩
  have le : positive P.i (step P (-ν)) ≤ positive P.i (-(step P ν)) := by
    apply subsumed (P := P)
    intro a h
    simpa only [step_form (P := P),map_neg,Int.cast_neg] using h
  exact le (part_step x r (-ν) ha)

theorem block_full (x : P.Apartment) (f : characterLattice P.S → ℝ) (a : characterLattice P.S) :
    P.apartment.filtrationBlock x f a ⊆ rootGroupPoints P.i a := by
  rintro _ ⟨u,hu,b,hb,rfl⟩
  refine Subgroup.mul_mem _ hu.1 ?_
  by_cases h : 2 • a ∈ relativeRoots P.i
  · rw [P.apartment.doubleFiltration_of_mem x a (f (2 • a)) h] at hb
    exact RelativeRoot.double_subgroup_le P.i a (Over.mk (𝟙 _)) hb.1
  rw [P.apartment.doubleFiltration_of_not_mem x a (f (2 • a)) h] at hb
  rw [Subgroup.mem_bot.mp hb]
  exact Subgroup.one_mem _

theorem block_le (Z : P.CentralizerFiltration) (x : P.Apartment) (r : ℝ≥0)
    (a : relativeRoots P.i) :
    P.apartment.filtrationBlock x (fun _ => (r:ℝ)) a.val ⊆
      (Z.moyPrasad x r : Set (rationalPoints G)) := by
  intro g hg
  exact (le_sup_right : P.apartment.sharpFiltration x (fun _ => (r : ℝ)) ≤ Z.moyPrasad x r)
    (le_iSup (fun b : relativeRoots P.i => Subgroup.closure
      (P.apartment.filtrationBlock x (fun _ => (r:ℝ)) b.val)) a (Subgroup.subset_closure hg))

end CuspidalInduction.RootMotion
