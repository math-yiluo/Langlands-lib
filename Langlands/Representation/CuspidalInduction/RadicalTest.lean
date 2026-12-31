import Langlands.Representation.CuspidalInduction.MiddleDepth
/-! Control the positive intersection by testing the root generators
one at a time. The weak zero case only uses unipotent coordinates,
never a product decomposition of the full connected point subgroup. -/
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
variable {x y : P.Apartment} {r s : ℝ≥0} {v : TranslationSpace P.i}
    {L B : Subgroup (rationalPoints G)}
include A

theorem radical_test (v : TranslationSpace P.i)
    (sub : L ≤ middle P.i v) (normal : ∀ l ∈ L, MovesGroup l B B)
    (center : Z.image r ≤ L)
    (zero : ∀ a : relativeRoots P.i, rootForm P.i a v = 0 → P.filtration x a.val r ≤ L)
    (pos : ∀ a : relativeRoots P.i, 0 < rootForm P.i a v → P.filtration x a.val r ≤ B) :
    positive P.i v ⊓ Z.moyPrasad x r ≤ B := by
  let U := positive P.i v
  let T := U ⊓ B
  have right : ∀ l ∈ L, MovesGroup l T T :=
    fun l hl => (A.normalizes v l (sub hl)).inf (normal _ hl)
  have motors : ∀ a : relativeRoots P.i, 0 < rootForm P.i a v →
      P.filtration x a.val r ≤ T := fun a ha => le_inf (radical_generator ha) (pos a ha)
  suffices hh : U ⊓ Z.moyPrasad x r ≤ T from hh.trans inf_le_right
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ r from zero_le) with e|hr
  · subst r
    rw [Z.moyPrasad_zero]
    obtain ⟨ν,_,hn,inc⟩ := A.in_chamber x v
    have ht : U ⊓ P.parahoricAt x ≤ L ⊔ T :=
      inc.trans (refined_sector (P := P) (r := 0) hn zero motors)
    intro g hg
    obtain ⟨l,hl,t,ht',eq⟩ := product_of_normalizes right (ht hg)
    have mem := U.mul_mem hg.1 (U.inv_mem ht'.1)
    rw [← eq,mul_inv_cancel_right] at mem
    have el : l = 1 := by
      simpa using separate (P := P) v 1 (Subgroup.one_mem _) l (sub hl) (by simpa using mem)
    rw [el,one_mul] at eq
    exact eq ▸ ht'
  apply positive_coordinate (P := P) v sub (show T ≤ U from inf_le_left)
  exact refined_order A hr v (fun l hl => A.normalizes_opposite v l (sub hl))
    right center zero (fun a ha => radical_generator (P := P) (a := a) (by simpa using ha)) motors

theorem to_filtered (p : parallel (P := P) v (y -ᵥ x))
    (normal : ∀ l ∈ P.parahoricAt y, MovesGroup l B B)
    (pos : ∀ a : relativeRoots P.i, 0 < rootForm P.i a v → P.filtration x a.val r ≤ B) :
    positive P.i v ⊓ Z.moyPrasad x r ≤ B := by
  let L := middle P.i v ⊓ P.parahoricAt y
  apply radical_test A v (show L ≤ middle P.i v from inf_le_left)
    (fun _ hl => normal _ hl.2) _ _ pos
  · exact le_inf (image_middle Z r v) ((Z.image_le_moyPrasad y r).trans (Z.moyPrasad_le_parahoricAt y r))
  intro a ha
  refine le_inf (tangent_generator ha) (le_trans ?_
    ((Z.filtration_le_moyPrasad y a r).trans (Z.moyPrasad_le_parahoricAt y r)))
  rw [shift a _ x y,p a ha,sub_zero]

theorem weak_stable (s : ℝ≥0) {g : rationalPoints G} (hg : g ∈ P.parahoricAt y) :
    MovesGroup g (Z.moyPrasad y s) (Z.moyPrasad y s) := by
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ s from zero_le) with e|hs
  · rw [← e,Z.moyPrasad_zero]
    exact MovesGroup.same hg
  have t := (A.at_one y 0).1 (Z.moyPrasad y s) ⟨⟨s,hs⟩,rfl⟩
  exact MovesGroup.of_subgroupOf t.1 t.2.1 hg

theorem shift_weak (p : parallel (P := P) v (y -ᵥ x))
    (inc : ∀ a : relativeRoots P.i, 0 < rootForm P.i a v →
      (s : ℝ) - rootForm P.i a (y -ᵥ x) ≤ r) :
    positive P.i v ⊓ Z.moyPrasad x r ≤ Z.moyPrasad y s := by
  apply to_filtered A p (fun _ hl => weak_stable A s hl)
  intro a ha
  apply le_trans _ (Z.filtration_le_moyPrasad y a s)
  rw [shift a _ x y]
  exact P.apartment.filtration_antitone x a.val (inc a ha)

theorem shift_strict (p : parallel (P := P) v (y -ᵥ x))
    (inc : ∀ a : relativeRoots P.i, 0 < rootForm P.i a v →
      (s : ℝ) - rootForm P.i a (y -ᵥ x) < r) :
    positive P.i v ⊓ Z.moyPrasad x r ≤ Z.moyPrasadPlus y s := by
  apply to_filtered A p (fun _ hl => A.stable hl s)
  intro a ha
  let t : ℝ≥0 := ⟨(r:ℝ) + rootForm P.i a (y -ᵥ x),
    s.coe_nonneg.trans (sub_lt_iff_lt_add.mp (inc a ha)).le⟩
  have lt : s < t := sub_lt_iff_lt_add.mp (inc a ha)
  refine (le_trans ?_ (Z.filtration_le_moyPrasad y a t)).trans (le_iSup₂_of_le t lt le_rfl)
  rw [shift a _ x y,show (t:ℝ) = (r:ℝ) + rootForm P.i a (y -ᵥ x) from rfl,add_sub_cancel_right]

end CuspidalInduction.RootMotion
