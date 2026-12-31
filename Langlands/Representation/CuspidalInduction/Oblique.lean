import Langlands.Representation.CuspidalInduction.FacetFix
import Langlands.Representation.CuspidalInduction.CarrierPath
/-! On the KP apartment the normalizer acts by the actual linear
translation action. Fixing the closed original facet fixes the whole
panel. A nontrivial image in the span reverses the normal. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.Connected
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}


open AffineRootSystem ValuationBuildingData
variable {Z : D.CentralizerFiltration} (h : RootMotion.RootData Z) {x y : D.Apartment}

open scoped RealInnerProductSpace
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

variable (tr : Transport D)
include h tr

theorem normal_reversed {S H : Set (TranslationSpace D.i)}
    (wall : S ⊆ H) (dim : Module.finrank ℝ (vectorSpan ℝ S) + 1 = Module.finrank ℝ (vectorSpan ℝ H))
    (hx : 0 ∈ S) (near : ∀ v ∈ S, v +ᵥ x ∈ facetClosure D.affineRoots x)
    (hy : y -ᵥ x ∈ H)
    {v : TranslationSpace D.i} (hv : v ∈ vectorSpan ℝ H) (ortho : ∀ a ∈ S, ⟪v,a⟫ = 0)
    (n : normalizerPoints D.i) (hn : n.val ∈ K D (D.apartmentMap x))
    (ne : n • y ≠ y) (hz : n • y -ᵥ x ∈ affineSpan ℝ H) :
    translationAction D.i n v = -v := by
  refine affine_flip (translationAction D.i n)
    (RootTranslationMetric.norm_translationAction D.i n) wall dim hx hy hz ?_ ?_ ?_ hv ?_
  · exact fun eq => ne (vsub_left_cancel eq)
  · rw [sub_zero,sub_zero,displacement n (fixes_facet h tr n hn (mem_facetClosure_self _ _))]
  · intro a ha
    simpa using fixes_vector h tr n hn (near a ha)
  exact fun a ha => by rw [sub_zero]; exact ortho a ha

theorem representative_opposite {S H : Set (TranslationSpace D.i)}
    (wall : S ⊆ H) (dim : Module.finrank ℝ (vectorSpan ℝ S) + 1 = Module.finrank ℝ (vectorSpan ℝ H))
    (hx : 0 ∈ S) (near : ∀ v ∈ S, v +ᵥ x ∈ facetClosure D.affineRoots x)
    (hy : y -ᵥ x ∈ H) (face : x ∈ facetClosure D.affineRoots y)
    {v : TranslationSpace D.i} (hv : v ∈ vectorSpan ℝ H) (ortho : ∀ a ∈ S, ⟪v,a⟫ = 0)
    {m : rationalPoints G} (hm : m ∈ K D (D.apartmentMap x))
    (ne : m • D.apartmentMap y ≠ D.apartmentMap y)
    (plane : ∀ a ∈ K D (D.apartmentMap y), ∀ z : D.Apartment,
      ‖z -ᵥ x‖ = ‖y -ᵥ x‖ → D.apartmentMap z = a • (m • D.apartmentMap y) → z -ᵥ x ∈ affineSpan ℝ H) :
    ∃ n : normalizerPoints D.i, n.val ∈ K D (D.apartmentMap x) ∧
      translationAction D.i n v = -v ∧
      ∃ d ∈ K D (D.apartmentMap y), ∃ e ∈ K D (D.apartmentMap y), d*n.val*e = m := by
  obtain ⟨n,hn,fx,ny,⟨a,ha,eq⟩,dc⟩ := distinct_rep h tr face hm ne
  rw [pair_eq h tr face] at ha dc
  have radius : ‖n • y -ᵥ x‖ = ‖y -ᵥ x‖ := by
    rw [← displacement n fx,RootTranslationMetric.norm_translationAction]
  exact ⟨n,hn,normal_reversed h tr wall dim hx near hy hv ortho n hn ny (plane _ ha _ radius eq),dc⟩

end CuspidalInduction.Connected
