import Langlands.Representation.CuspidalInduction.MiddleDepth

/-! Ordered group factorizations and genuine pairs at weak positive and
all strict depths. The middle group is the literal intersection. -/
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

include A in
theorem positive_order (x : P.Apartment) (r : ℝ≥0) (hr : 0 < r) (v : TranslationSpace P.i) :
    let K := Z.moyPrasad x r
    OrderedOnto K (positive P.i (-v) ⊓ K) (middle P.i v ⊓ K) (positive P.i v ⊓ K) := by
  apply refined_order A hr v
  · exact fun l hl => (A.normalizes_opposite v l hl.1).inf (MovesGroup.same hl.2)
  · exact fun l hl => (A.normalizes v l hl.1).inf (MovesGroup.same hl.2)
  · exact le_inf (image_middle Z r v) (Z.image_le_moyPrasad x r)
  · exact fun a ha => le_inf (tangent_generator ha) (Z.filtration_le_moyPrasad x a r)
  · intro a ha
    exact le_inf (radical_generator (P := P) (a := a) (by simpa using ha))
      (Z.filtration_le_moyPrasad x a r)
  exact fun a ha => le_inf (radical_generator ha) (Z.filtration_le_moyPrasad x a r)

include A in
theorem strict_order (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i) :
    let K := Z.moyPrasadPlus x r
    OrderedOnto K (positive P.i (-v) ⊓ K) (middle P.i v ⊓ K)
      (positive P.i v ⊓ K) := by
  intro _ g hg
  obtain ⟨t,lt,ht⟩ := (RootData.strict_mem Z x r g).mp hg
  obtain ⟨q,hq,l,hl,u,hu,e⟩ := positive_order A x t (lt_of_le_of_lt (show (0 : ℝ≥0) ≤ r from zero_le) lt) v g ht
  have sub : Z.moyPrasad x t ≤ Z.moyPrasadPlus x r := le_iSup₂_of_le t lt le_rfl
  exact ⟨q,⟨hq.1,sub hq.2⟩,l,⟨hl.1,sub hl.2⟩,u,⟨hu.1,sub hu.2⟩,e⟩


attribute [local instance] affineSource pointTopology

def atPoint {K : Subgroup (rationalPoints G)} (v : TranslationSpace P.i)
    (onto : OrderedOnto K (positive P.i (-v) ⊓ K) (middle P.i v ⊓ K)
      (positive P.i v ⊓ K)) :
    AtPoint K (middle P.i v ⊓ K) (positive P.i v) (positive P.i (-v)) :=
  from_closed_product (ordered (P := P) v onto) (A.normalizes v) (A.normalizes_opposite v)
    (A.radical_closed v) (A.radical_closed (-v))

def strict_point (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i) :
    AtPoint (Z.moyPrasadPlus x r) (middle P.i v ⊓ Z.moyPrasadPlus x r)
      (positive P.i v) (positive P.i (-v)) :=
  atPoint A v (strict_order A x r v)

def positive_point (x : P.Apartment) (r : ℝ≥0) (hr : 0 < r) (v : TranslationSpace P.i) :
    AtPoint (Z.moyPrasad x r) (middle P.i v ⊓ Z.moyPrasad x r)
      (positive P.i v) (positive P.i (-v)) :=
  atPoint A v (positive_order A x r hr v)

end CuspidalInduction.RootMotion
