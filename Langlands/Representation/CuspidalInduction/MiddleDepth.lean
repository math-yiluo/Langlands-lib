import Langlands.Representation.CuspidalInduction.RestrictedOrder
/-! Exact generators of the middle intersection at positive depth.
The strict zero case follows by passing to the actual directed union. -/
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
variable {x y : P.Apartment} {r : ℝ≥0} {v : TranslationSpace P.i}

def neutral (Z : P.CentralizerFiltration) (x : P.Apartment)
    (r : ℝ≥0) (v : TranslationSpace P.i) : Subgroup (rationalPoints G) :=
  Z.image r ⊔ ⨆ a : relativeRoots P.i, ⨆ _ : rootForm P.i a v = 0,
    P.filtration x a.val r

theorem radical_generator {a : relativeRoots P.i}
    (ha : 0 < rootForm P.i a v) :
    P.filtration x a.val r ≤ positive P.i v :=
  (P.apartment.filtration_le_rootGroupPoints x a.val r).trans (generator P.i _ v a ha)

theorem tangent_generator {a : relativeRoots P.i}
    (ha : rootForm P.i a v = 0) :
    P.filtration x a.val r ≤ middle P.i v :=
  le_sup_of_le_right ((P.apartment.filtration_le_rootGroupPoints x a.val r).trans
    (generator P.i _ v a ha))

theorem neutral_le (Z : P.CentralizerFiltration) (x : P.Apartment)
    (r : ℝ≥0) (v : TranslationSpace P.i) :
    neutral Z x r v ≤ middle P.i v ⊓ Z.moyPrasad x r :=
  sup_le (le_inf (image_middle Z r v) (Z.image_le_moyPrasad x r))
    (iSup₂_le fun a ha => le_inf (tangent_generator ha) (Z.filtration_le_moyPrasad x a r))

include A in
theorem middle_level (x : P.Apartment) (hr : 0 < r) (v : TranslationSpace P.i) :
    middle P.i v ⊓ Z.moyPrasad x r = neutral Z x r v := by
  have sub := (neutral_le Z x r v).trans inf_le_left
  refine le_antisymm (middle_coordinate (P := P) v sub ?_) (neutral_le Z x r v)
  apply refined_order A hr v
  · exact fun l hl => A.normalizes_opposite v l (sub hl)
  · exact fun l hl => A.normalizes v l (sub hl)
  · exact le_sup_left
  · exact fun a ha => le_sup_of_le_right (le_iSup₂_of_le a ha le_rfl)
  · intro a ha
    exact radical_generator (P := P) (a := a) (by simpa using ha)
  exact fun _ ha => radical_generator ha

theorem shift (a : relativeRoots P.i) (r : ℝ) (x y : P.Apartment) :
    P.filtration y a.val r = P.filtration x a.val (r - rootForm P.i a (y -ᵥ x)) := by
  simpa only [vsub_vadd] using P.apartment.filtration_vadd x (y -ᵥ x) a r

def parallel (v w : TranslationSpace P.i) : Prop :=
  ∀ a : relativeRoots P.i, rootForm P.i a v = 0 → rootForm P.i a w = 0

include A in
theorem middle_weak (hr : 0 < r) (p : parallel (P := P) v (y -ᵥ x)) :
    middle P.i v ⊓ Z.moyPrasad x r = middle P.i v ⊓ Z.moyPrasad y r := by
  rw [middle_level A x hr,middle_level A y hr,neutral,neutral]
  congr 1
  apply iSup_congr
  intro a
  apply iSup_congr
  intro ha
  rw [shift a _ x y,p a ha,sub_zero]

include A in
theorem middle_strict (r : ℝ≥0) (p : parallel (P := P) v (y -ᵥ x)) :
    middle P.i v ⊓ Z.moyPrasadPlus x r = middle P.i v ⊓ Z.moyPrasadPlus y r := by
  ext g
  rw [Subgroup.mem_inf,Subgroup.mem_inf,RootData.strict_mem Z x,
    RootData.strict_mem Z y]
  apply and_congr_right
  intro hg
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  have e := middle_weak A (lt_of_le_of_lt (show (0:ℝ≥0) ≤ r from zero_le) ht) p
  exact ⟨fun h => (show g ∈ middle P.i v ⊓ Z.moyPrasad y t by rw [← e];exact ⟨hg,h⟩).2,
    fun h => (show g ∈ middle P.i v ⊓ Z.moyPrasad x t by rw [e];exact ⟨hg,h⟩).2⟩

end CuspidalInduction.RootMotion
