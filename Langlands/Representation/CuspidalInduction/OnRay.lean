import Langlands.Representation.CuspidalInduction.RadicalTest
/-! Weak and strict intersections move monotonically on real rays,
even on a wall. The strict improvement for a positive displacement
is the input to the depth-lowering argument. -/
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
open Filter Topology
variable {x y : P.Apartment} {r : ℝ≥0} {v w : TranslationSpace P.i}

def forwardCone (v w : TranslationSpace P.i) : Prop :=
  parallel (P := P) v w ∧ ∀ a : relativeRoots P.i,
    0 < rootForm P.i a v → 0 ≤ rootForm P.i a w

theorem parallel_mul (v : TranslationSpace P.i) (t : ℝ) :
    parallel (P := P) v (t • v) := by
  intro a ha
  rw [map_smul,ha,smul_zero]

theorem forward_mul (v : TranslationSpace P.i) {t : ℝ} (ht : 0 ≤ t) :
    forwardCone (P := P) v (t • v) := by
  refine ⟨parallel_mul (P := P) v t,?_⟩
  intro a ha
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg ht ha.le

include A

theorem grows_weak (r : ℝ≥0) (p : forwardCone (P := P) v (y -ᵥ x)) :
    positive P.i v ⊓ Z.moyPrasad x r ≤ positive P.i v ⊓ Z.moyPrasad y r :=
  le_inf inf_le_left (shift_weak A p.1 (fun a ha => sub_le_self _ (p.2 a ha)))

theorem grows_strict (r : ℝ≥0) (p : forwardCone (P := P) v (y -ᵥ x)) :
    positive P.i v ⊓ Z.moyPrasadPlus x r ≤ positive P.i v ⊓ Z.moyPrasadPlus y r := by
  intro g hg
  obtain ⟨s,lt,hs⟩ := (RootData.strict_mem Z x r g).mp hg.2
  exact ⟨hg.1,(RootData.strict_mem Z y r g).mpr
    ⟨s,lt,(grows_weak A s p (show g ∈ positive P.i v ⊓ Z.moyPrasad x s from ⟨hg.1,hs⟩)).2⟩⟩

theorem step_strict (r : ℝ≥0) (x : P.Apartment) (v : TranslationSpace P.i)
    {t : ℝ} (ht : 0 < t) :
    positive P.i v ⊓ Z.moyPrasad x r ≤ Z.moyPrasadPlus ((t • v) +ᵥ x) r := by
  apply shift_strict A
  · rw [vadd_vsub]
    exact parallel_mul (P := P) v t
  intro a ha
  rw [vadd_vsub,map_smul,smul_eq_mul]
  exact sub_lt_self _ (mul_pos ht ha)

theorem move_same (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i)
    (flat : ∀ᶠ t : ℝ in 𝓝[>] 0, Z.moyPrasadPlus ((t • v) +ᵥ x) r = Z.moyPrasadPlus x r) :
    positive P.i v ⊓ Z.moyPrasad x r ≤ Z.moyPrasadPlus x r := by
  obtain ⟨t,eq,ht⟩ := (flat.and eventually_mem_nhdsWithin).exists
  exact (step_strict A r x v (show 0 < t from ht)).trans eq.le

def ray (x : P.Apartment) (v : TranslationSpace P.i) (t : ℝ) :=
  (t • v) +ᵥ x

omit A in
theorem ray_diff (x : P.Apartment) (v : TranslationSpace P.i) (a b : ℝ) :
    ray (P := P) x v b -ᵥ ray (P := P) x v a = (b-a) • v := by
  rw [ray,ray,vadd_vsub_vadd_cancel_right,sub_smul]

theorem grow (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i) {a b : ℝ} (ab : a ≤ b) :
    positive P.i v ⊓ Z.moyPrasadPlus (ray (P := P) x v a) r ≤
      positive P.i v ⊓ Z.moyPrasadPlus (ray (P := P) x v b) r := by
  apply grows_strict A
  rw [ray_diff]
  exact forward_mul (P := P) v (sub_nonneg.mpr ab)

theorem shrink (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i) {a b : ℝ} (ab : a ≤ b) :
    positive P.i (-v) ⊓ Z.moyPrasadPlus (ray (P := P) x v b) r ≤
      positive P.i (-v) ⊓ Z.moyPrasadPlus (ray (P := P) x v a) r := by
  apply grows_strict A
  rw [ray_diff,← neg_sub b a,neg_smul,← smul_neg]
  exact forward_mul (P := P) (-v) (sub_nonneg.mpr ab)

theorem constant (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i) (a b : ℝ) :
    middle P.i v ⊓ Z.moyPrasadPlus (ray (P := P) x v a) r =
      middle P.i v ⊓ Z.moyPrasadPlus (ray (P := P) x v b) r := by
  apply middle_strict A
  rw [ray_diff]
  exact parallel_mul (P := P) v (b-a)

end CuspidalInduction.RootMotion
