import Langlands.Representation.CuspidalInduction.Oblique
import Langlands.Representation.CuspidalInduction.RootMotion
import Langlands.Representation.CuspidalInduction.PanelGroup

/-! Wall switch in the rational building. No assumed opposition of
germs, geometric opposite double coset, or swap of root groups. The
input about support is the affine-span test in a single chart. -/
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
open RootMotion
set_option maxHeartbeats 800000 in
theorem wall_step [TopologicalSpace D.ReducedBuilding]
    {S H : Set (TranslationSpace D.i)}
    (wall : S ⊆ H) (dim : Module.finrank ℝ (vectorSpan ℝ S) + 1 = Module.finrank ℝ (vectorSpan ℝ H))
    (hx : 0 ∈ S) (near : ∀ v ∈ S, v +ᵥ x ∈ facetClosure D.affineRoots x)
    (hy : y -ᵥ x ∈ H) (face : x ∈ facetClosure D.affineRoots y)
    {v : TranslationSpace D.i} (hv : v ∈ vectorSpan ℝ H) (ortho : ∀ a ∈ S, ⟪v,a⟫ = 0)
    {J I : Subgroup (rationalPoints G)}
    (factors : PanelGroup (K D (D.apartmentMap x)) (K D (D.apartmentMap y))
      J I (middle D.i v) (positive D.i v) (positive D.i (-v)))
    {line : D.ReducedBuilding → D.ReducedBuilding → ℝ → D.ReducedBuilding}
    {seg : D.ReducedBuilding → D.ReducedBuilding → Set D.ReducedBuilding}
    (paths : Segments line seg)
    (equiv : ∀ (g : rationalPoints G) a b r, r ∈ Set.Icc (0:ℝ) 1 →
      line (g • a) (g • b) r = g • line a b r)
    {R : Set D.ReducedBuilding} (inv : ∀ g : rationalPoints G, ∀ t ∈ R, g • t ∈ R)
    (spanned : ∀ z, ‖z -ᵥ x‖ = ‖y -ᵥ x‖ → seg (D.apartmentMap y) (D.apartmentMap z) ⊆ R →
      z -ᵥ x ∈ affineSpan ℝ H)
    (m : rationalPoints G) (hm : m ∈ positive D.i v ⊓ I)
    (small : m ∉ positive D.i v ⊓ J)
    (path : seg (m • D.apartmentMap y) (D.apartmentMap y) ⊆ R) :
    Switch (positive D.i v ⊓ I) (positive D.i (-v) ⊓ J) m := by
  have connected : m ∈ K D (D.apartmentMap x) :=
    (show m ∈ positive D.i v ⊓ K D (D.apartmentMap x) by rw [factors.outgoing];exact hm).2
  have ne : m • D.apartmentMap y ≠ D.apartmentMap y :=
    fun e => factors.not_in hm small ((belongs D).mpr ⟨connected.1,e⟩)
  have plane : ∀ a ∈ K D (D.apartmentMap y), ∀ z : D.Apartment,
      ‖z -ᵥ x‖ = ‖y -ᵥ x‖ → D.apartmentMap z = a • (m • D.apartmentMap y) → z -ᵥ x ∈ affineSpan ℝ H := by
    intro a ha z radius eq
    apply spanned z radius
    rw [eq]
    exact paths.to_chart equiv inv ((belongs D).mp ha).2 path
  obtain ⟨n,hn,flip,dc⟩ := representative_opposite h tr wall dim hx near hy face hv ortho connected ne plane
  obtain ⟨fwd,bwd,levi⟩ := swap D.i n flip
  exact factors.switch hn fwd bwd levi dc

end CuspidalInduction.Connected
