import Langlands.Representation.CuspidalInduction.RayLimit
import Langlands.Representation.CuspidalInduction.LineApartment
import Langlands.Representation.CuspidalInduction.MiddleLine
import Langlands.Representation.CuspidalInduction.GermType

/-! From a connected transporter of a short germ to a product
without the middle factor. A transporter that fixes a whole ray
cannot have a nonidentity opposite factor. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}


open AffineRootSystem ValuationBuildingData
open Langlands.GroupScheme.RealTorusSpace
open scoped NNReal
variable (h : Actual.ChartData D)
open Filter Topology
variable (x : D.Apartment) (v : TranslationSpace D.i)
    {g : rationalPoints G}

def track (D : ParahoricBuildingData G) (x : D.Apartment) (v : TranslationSpace D.i) :=
  fun t : ℝ => D.apartmentMap (ray (P := D) x v t)

include h

theorem parahoric_fixed {y : D.Apartment} (hg : g ∈ D.parahoricAt y) :
    g ∈ D.zeroSubgroup ∧ g • D.apartmentMap y = D.apartmentMap y := by
  rw [← h.tr.standard] at hg
  exact (Connected.belongs D).mp hg

theorem forward_fixed (hg : g ∈ positive D.i v ⊓ D.parahoricAt x) :
    FixesPath (track D x v) g := by
  intro t ht
  have p : forwardCone (P := D) v ((t • v +ᵥ x) -ᵥ x) := by
    rw [vadd_vsub]
    exact forward_mul (P := D) v ht
  have le := grows_weak h.data 0 p
  rw [h.Z.moyPrasad_zero,h.Z.moyPrasad_zero] at le
  exact (parahoric_fixed h (le hg).2).2

theorem middle_fixed (hg : g ∈ middle D.i v ⊓ D.parahoricAt x) :
    ∀ y : D.Apartment, parallel (P := D) v (y -ᵥ x) →
      g • D.apartmentMap y = D.apartmentMap y := by
  intro y p
  rw [middle_zero h p] at hg
  exact (parahoric_fixed h hg.2).2

theorem split_germ (hg : g ∈ D.parahoricAt x)
    (fix : ∀ᶠ t : ℝ in 𝓝[>] 0, g • track D x v t = track D x v t) :
    ∃ u ∈ positive D.i v ⊓ D.parahoricAt x,
      ∃ l ∈ middle D.i v ⊓ D.parahoricAt x,
      ∃ q ∈ positive D.i (-v) ⊓ h.Z.moyPrasadPlus x 0, u*l*q = g := by
  have near := (incident_near h x v).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨t,face,fx,ht⟩ := (near.and (fix.and eventually_mem_nhdsWithin)).exists
  apply germ_order h.data (show 0 < t from ht) face
  rw [← h.tr.standard]
  exact (Connected.belongs D).mpr ⟨(parahoric_fixed h hg).1,fx⟩

theorem adjusted (r : ℝ≥0) (hg : g ∈ D.parahoricAt x)
    (fix : ∀ᶠ t : ℝ in 𝓝[>] 0, g • track D x v t = track D x v t) :
    ∃ l ∈ middle D.i v ⊓ D.parahoricAt x,
      GermProduct (h.Z.moyPrasadPlus x r) (middle D.i v ⊓ h.Z.moyPrasadPlus x r)
        (positive D.i v) (positive D.i (-v)) (g*l⁻¹) ∧
      ∀ y : D.Apartment, parallel (P := D) v (y -ᵥ x) →
        (g*l⁻¹) • D.apartmentMap y = g • D.apartmentMap y := by
  obtain ⟨u,hu,l,hl,q,hq,eq⟩ := split_germ h x v hg fix
  refine ⟨l,hl,GermProduct.remove_middle hu.1 hq.1 (h.data.stable hu.2 r) (h.data.stable hl.2 r)
    (h.data.stable (RootData.strict_sub h.Z x 0 hq.2) r) (h.data.normalizes_opposite v l hl.1)
    eq.symm (fun a ha => h.data.normalizes v a ha.1)
    (fun a ha => h.data.normalizes_opposite v a ha.1),?_⟩
  intro y p
  rw [mul_smul,inv_smul_eq_iff.mpr (middle_fixed h x v hl y p).symm]

theorem split_ray (hg : g ∈ D.parahoricAt x) (fix : FixesPath (track D x v) g) :
    ∃ u ∈ positive D.i v ⊓ D.parahoricAt x,
      ∃ l ∈ middle D.i v ⊓ D.parahoricAt x, u*l = g := by
  apply ray_factors (track D x v) fix
    (split_germ h x v hg (eventually_mem_nhdsWithin.mono fun t ht => fix t (le_of_lt ht)))
  · exact fun _ hu => forward_fixed h x v hu
  · intro l hl t _
    apply middle_fixed h x v hl (ray (P := D) x v t)
    rw [ray,vadd_vsub]
    exact parallel_mul (P := D) v t
  intro q hq fp
  apply opposite_vanish h.data x v hq.1
  intro t ht
  rw [← h.tr.standard]
  exact (Connected.belongs D).mpr
    ⟨(parahoric_fixed h (RootData.strict_sub h.Z x 0 hq.2)).1,fp t ht⟩

end CuspidalInduction.RootMotion
