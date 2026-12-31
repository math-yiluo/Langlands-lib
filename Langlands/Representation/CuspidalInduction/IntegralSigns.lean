import Langlands.Representation.CuspidalInduction.RootContraction
import Langlands.Representation.CuspidalInduction.RootMotion
import Langlands.GroupScheme.Rational.GenericCocharacter
import Langlands.GroupScheme.Rational.RootSubgroupSeparation
import Langlands.LinearAlgebra.RootFaceReflection

/-! Integral periods with prescribed positive, negative and zero relative
roots. The second period refines the zero part into a generic order. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}

def Signs (v : TranslationSpace P.i) (m : cocharacterLattice P.S) : Prop :=
  ∀ a : relativeRoots P.i,
    (0 < latticePairing P.S a.val m ↔ 0 < rootForm P.i a v) ∧
    (latticePairing P.S a.val m < 0 ↔ rootForm P.i a v < 0)

theorem integral (v : TranslationSpace P.i) : ∃ m, Signs (P := P) v m := by
  classical
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (rootAnnihilator P.i) v
  let _ := relative_roots_finite P
  let J := (Set.finite_coe_iff.mp (relative_roots_finite P)).toFinset
  obtain ⟨m,hm⟩ := Langlands.LinearAlgebra.RootFaceCone.exists_int_sign_realization
    (J ∪ J.image Neg.neg) (latticePairing P.S) (eval P.S) (eval_tmul P.S) w
  refine ⟨m, fun a => ?_⟩
  have ha : a.val ∈ J := (Set.finite_coe_iff.mp (relative_roots_finite P)).mem_toFinset.mpr a.property
  have h := hm (-a.val) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  simp only [map_neg,LinearMap.neg_apply,eval_neg_char,neg_pos] at h
  exact ⟨hm a.val (Finset.mem_union_left _ ha),h⟩

variable {v : TranslationSpace P.i} {m : cocharacterLattice P.S}

theorem Signs.neg (s : Signs (P := P) v m) : Signs (P := P) (-v) (-m) := by
  intro a
  simpa only [map_neg,neg_pos,neg_lt_zero] using And.intro (s a).2 (s a).1

theorem Signs.zero (s : Signs (P := P) v m) (a : relativeRoots P.i) :
    latticePairing P.S a.val m = 0 ↔ rootForm P.i a v = 0 := by
  constructor
  · intro e
    exact le_antisymm (le_of_not_gt fun h => ((s a).1.mpr h).ne' e)
      (le_of_not_gt fun h => ((s a).2.mpr h).ne e)
  intro e
  exact le_antisymm (le_of_not_gt fun h => ((s a).1.mp h).ne' e)
    (le_of_not_gt fun h => ((s a).2.mp h).ne e)

theorem Signs.generic (s : Signs (P := P) v m) :
    ∃ ν : cocharacterLattice P.S, IsGenericCocharacter P.i ν ∧
      (∀ a : relativeRoots P.i, 0 < rootForm P.i a v → 0 < latticePairing P.S a.val ν) ∧
      ∀ a : relativeRoots P.i, 0 < latticePairing P.S a.val ν → 0 ≤ rootForm P.i a v := by
  classical
  let _ : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨n,hn⟩ := P.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter P.i
  let _ := relative_roots_finite P
  let _ := Fintype.ofFinite (relativeRoots P.i)
  let b (a : relativeRoots P.i) := |latticePairing P.S a.val n|
  let d : ℤ := (∑ a, b a) + 1
  have signs (a : relativeRoots P.i) :
      (0 < latticePairing P.S a.val m → 0 < latticePairing P.S a.val (d • m + n)) ∧
      (latticePairing P.S a.val m < 0 → latticePairing P.S a.val (d • m + n) < 0) := by
    have bound : |latticePairing P.S a.val n| < d :=
      lt_of_le_of_lt (Finset.single_le_sum (f := b) (fun a _ => abs_nonneg _) (Finset.mem_univ a))
        (lt_add_one _)
    have e := abs_lt.mp bound
    rw [map_add,map_zsmul,smul_eq_mul]
    constructor <;> intro t <;> nlinarith
  refine ⟨d • m + n,?_,fun a h => (signs a).1 ((s a).1.mpr h),
    fun a h => le_of_not_gt (fun k => lt_asymm h ((signs a).2 ((s a).2.mpr k)))⟩
  intro a ha
  rcases lt_trichotomy (latticePairing P.S a m) 0 with h|h|h
  · exact ((signs ⟨a,ha⟩).2 h).ne
  · rw [map_add,map_zsmul,h,smul_zero,zero_add]
    exact hn a ha
  exact ((signs ⟨a,ha⟩).1 h).ne'

theorem radical_le (pos : ∀ a : relativeRoots P.i, 0 < rootForm P.i a v →
    0 < latticePairing P.S a.val m) :
    positive P.i v ≤ (Dynamic.unipotent (CommGroupScheme.groupHom m ≫ P.i)).carrier
      (Over.mk (𝟙 _)) := by
  exact iSup_le fun a => iSup_le fun ha =>
    RelativeRoot.subgroup_le_dynamicUnipotent P.i m (pos a ha) (Over.mk (𝟙 _))

end CuspidalInduction.RootMotion
