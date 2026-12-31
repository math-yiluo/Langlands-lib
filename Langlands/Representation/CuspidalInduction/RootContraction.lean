import Langlands.Representation.CuspidalInduction.UniformizerPeriod
import Langlands.Representation.CuspidalInduction.SplittingDepth
import Langlands.Geometry.Building.CocharacterUniformizerProof

/-! Every root generator occurring in the strict KP filtration can be
moved into any identity neighborhood, using integral periods. Neither
a parabolic choice nor a separability assumption on the coefficients occurs. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace

theorem large_negative {L : Type*} [AddCommGroup L] (f : L →ₗ[ℤ] ℤ)
    (h : f ≠ 0) (b : ℝ) : ∃ m, b < -(f m : ℝ) := by
  have ex : ∃ m, f m ≠ 0 := by
    by_contra! h'
    exact h (LinearMap.ext h')
  obtain ⟨m,hm⟩ := ex
  have ex' : ∃ y, f y ≤ -1 := by
    rcases lt_or_gt_of_ne hm with l|g
    · exact ⟨m, by omega⟩
    exact ⟨-m, by rw [map_neg]; omega⟩
  obtain ⟨y,hy⟩ := ex'
  obtain ⟨n,hn⟩ := exists_nat_gt b
  refine ⟨n • y, hn.trans_le ?_⟩
  rw [map_nsmul,nsmul_eq_mul]
  have h' : (f y : ℝ) ≤ -1 := by exact_mod_cast hy
  push_cast
  linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) n)]

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}

theorem large_period (a : relativeRoots P.i) (b : ℝ) :
    ∃ (g : rationalPoints G) (d : TranslationSpace P.i),
      b < rootForm P.i a d ∧
      ∀ x : P.Apartment, g • P.apartmentMap x = P.apartmentMap (d +ᵥ x) := by
  have perf := CocharacterUniformizer.latticePairing_isPerfPair F P.S
    P.isMaximalSplitTorus.isSplitSubtorus.1
  have ne : latticePairing P.S a.val ≠ 0 := by
    intro e
    exact (mem_relativeRoots.mp a.property).1
      (perf.bijective_left.injective (e.trans (map_zero _).symm))
  obtain ⟨m,hm⟩ := large_negative _ ne b
  obtain ⟨g,hg⟩ := kp_periods (P := P) (fun t => ⟨_, lattice_translation P t⟩) m
  refine ⟨g,_,?_,hg⟩
  change b < rootForm P.i a (Submodule.Quotient.mk _)
  rw [rootForm_mk,eval_tmul,neg_one_mul]
  exact hm

variable [TopologicalSpace (rationalPoints G)] [TopologicalSpace P.ReducedBuilding]
    (D : DepthGeometry (rationalPoints G) P.ReducedBuilding)
    (Z : P.CentralizerFiltration)
    (chart : ∀ x r, D.K (P.apartmentMap x) r = Z.moyPrasadPlus x r)
include chart

theorem root_small (x : P.Apartment) (a : relativeRoots P.i) (s : ℝ)
    {u : rationalPoints G} (hu : u ∈ P.apartment.filtration x a.val s) :
    Cover.Small u := by
  intro W hW
  obtain ⟨r,_,hr⟩ := (D.basis (P.apartmentMap x)).mem_iff.mp hW
  obtain ⟨t,ht⟩ := exists_gt r
  obtain ⟨g,d,hd,act⟩ := large_period (P := P) a (t - s)
  have hu' : u ∈ D.K (g • P.apartmentMap x) r := by
    rw [act,chart]
    apply (show Z.moyPrasad (d +ᵥ x) t ≤ Z.moyPrasadPlus (d +ᵥ x) r from
      le_iSup₂_of_le _ ht le_rfl)
    rw [kp_weak]
    apply le_sup_of_le_right (le_iSup (fun i : relativeRoots P.i =>
      P.apartment.filtration (d +ᵥ x) i.val t) a)
    rw [P.apartment.filtration_vadd]
    exact P.apartment.filtration_antitone x a.val (by linarith : (t:ℝ) - rootForm P.i a d ≤ s) hu
  refine ⟨g⁻¹,hr ?_⟩
  have m := (D.conj g⁻¹ (g • P.apartmentMap x) r u).mp hu'
  rw [inv_smul_smul] at m
  exact m

end CuspidalInduction
