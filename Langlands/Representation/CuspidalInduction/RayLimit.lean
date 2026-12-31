import Langlands.Representation.CuspidalInduction.OnRay
import Langlands.Geometry.Building.ChamberFiltration
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! Exhaustion of a real ray by point filtrations and contraction of
its opposite parahoric intersections. No arbitrary discrete sequence
of depths or finite quotient of the full stabilizer is used. -/
noncomputable section
namespace CuspidalInduction
open Filter Topology

def eventuallyIn {G I : Type*} [Group G] (l : Filter I) (B : I → Subgroup G) : Subgroup G where
  carrier := {g | ∀ᶠ i in l, g ∈ B i}
  one_mem' := Eventually.of_forall fun _ => Subgroup.one_mem _
  mul_mem' := fun ha hb => (Eventually.and ha hb).mono fun _ h => Subgroup.mul_mem _ h.1 h.2
  inv_mem' := fun ha => Eventually.mono ha fun _ h => Subgroup.inv_mem _ h

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
open scoped NNReal
variable {Z : P.CentralizerFiltration} (A : RootData Z)
open Langlands.AlgebraicGeometry.PointTopology

theorem exhaust (Z : P.CentralizerFiltration) (x : P.Apartment)
    (v : TranslationSpace P.i) (r : ℝ≥0) :
    positive P.i v ≤ eventuallyIn atTop
      (fun t : ℝ => Z.moyPrasadPlus (ray (P := P) x v t) r) := by
  apply iSup_le
  intro a
  apply iSup_le
  intro ha g hg
  by_cases e : g = 1
  · exact e.symm ▸ Subgroup.one_mem _
  obtain ⟨ψ,_,_,val⟩ := P.apartment.exists_extendedAffineRoot_of_ne_one x a.property hg e
  obtain ⟨s,lt⟩ := exists_gt r
  change ∀ᶠ t : ℝ in atTop, g ∈ Z.moyPrasadPlus (ray (P := P) x v t) r
  filter_upwards [eventually_ge_atTop (((s : ℝ) - ψ x) / rootForm P.i a v)] with t ht
  apply (RootData.strict_mem Z _ _ _).mpr
  refine ⟨s,lt,Z.filtration_le_moyPrasad _ a s ?_⟩
  rw [shift a _ x _,ray,vadd_vsub,map_smul,smul_eq_mul]
  refine ⟨hg,?_⟩
  rw [val,WithTop.coe_le_coe]
  linarith [(div_le_iff₀ ha).mp ht]

theorem exhaust_sequence (Z : P.CentralizerFiltration) (x : P.Apartment)
    (v : TranslationSpace P.i) (r : ℝ≥0)
    {t : ℕ → ℝ} (inf : Tendsto t atTop atTop)
    {g : rationalPoints G} (hg : g ∈ positive P.i v) :
    ∃ i, g ∈ Z.moyPrasadPlus (ray (P := P) x v (t i)) r := by
  have he : ∀ᶠ a : ℝ in atTop, g ∈ Z.moyPrasadPlus (ray (P := P) x v a) r := exhaust Z x v r hg
  exact (inf.eventually he).exists

include A

theorem contracting (x : P.Apartment) (v : TranslationSpace P.i) (r s : ℝ≥0) :
    ∀ᶠ t : ℝ in atTop, positive P.i (-v) ⊓ Z.moyPrasad (ray (P := P) x v t) r ≤
      Z.moyPrasadPlus x s := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  let _ : Finite (relativeRoots P.i) :=
    (P.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots P.i).to_subtype
  have large : ∀ᶠ t : ℝ in atTop, ∀ a : relativeRoots P.i, 0 < rootForm P.i a (-v) →
      (s:ℝ) < t * rootForm P.i a (-v) := by
    apply eventually_all.mpr
    intro a
    filter_upwards [eventually_gt_atTop ((s:ℝ) / rootForm P.i a (-v))] with t ht ha
    exact (div_lt_iff₀ ha).mp ht
  filter_upwards [large] with t ht
  have diff : x -ᵥ ray (P := P) x v t = t • (-v) := by
    rw [← neg_vsub_eq_vsub_rev,ray,vadd_vsub,smul_neg]
  apply shift_strict A
  · rw [diff]
    exact parallel_mul (P := P) (-v) t
  intro a ha
  rw [diff,map_smul,smul_eq_mul]
  exact (sub_neg.mpr (ht a ha)).trans_le r.coe_nonneg

theorem separated (x : P.Apartment) {g : rationalPoints G}
    (small : ∀ s, g ∈ Z.moyPrasadPlus x s) : g = 1 := by
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  by_contra ne
  have mem : ({g}ᶜ : Set (rationalPoints G)) ∈ 𝓝 1 :=
    isClosed_singleton.isOpen_compl.mem_nhds (show (1 : rationalPoints G) ≠ g from Ne.symm ne)
  obtain ⟨r,_,sub⟩ := (A.neighbourhoods x).mem_iff.mp mem
  exact sub (small r) rfl

theorem opposite_vanish (x : P.Apartment) (v : TranslationSpace P.i)
    {g : rationalPoints G} (hg : g ∈ positive P.i (-v))
    (along : ∀ t : ℝ, 0 ≤ t → g ∈ P.parahoricAt (ray (P := P) x v t)) : g = 1 := by
  apply separated A x
  intro s
  obtain ⟨t,ht,cut⟩ := ((eventually_ge_atTop (0 : ℝ)).and (contracting A x v 0 s)).exists
  apply cut
  rw [Z.moyPrasad_zero]
  exact ⟨hg,along t ht⟩

end RootMotion
end CuspidalInduction
