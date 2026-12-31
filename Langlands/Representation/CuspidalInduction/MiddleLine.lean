import Langlands.Representation.CuspidalInduction.PeriodShift
/-! The middle intersection at depth zero. At each base point use an
integral cocharacter with the same signs as the desired direction.
The two short segments lie in the same original facets. Local constancy
on the parameter line then gives the whole line. -/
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

theorem step_neg (D : ParahoricBuildingData G) (lam : cocharacterLattice D.S) :
    step D (-lam) = -step D lam := by
  rw [step,step,TensorProduct.tmul_neg,map_neg]

include h in
theorem step_interval (x : D.Apartment) (v : TranslationSpace D.i)
    {lam : cocharacterLattice D.S} (s : Signs (P := D) v lam)
    {m : rationalPoints G} (hl : m ∈ middle D.i v)
    (fix : m • D.apartmentMap x = D.apartmentMap x)
    {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    m • D.apartmentMap (t • step D lam +ᵥ x) = D.apartmentMap (t • step D lam +ᵥ x) := by
  rcases le_total 0 t with ht0|ht0
  · exact step_fixed h x v s hl fix ⟨ht0,ht.2⟩
  have neg : m ∈ middle D.i (-v) := by simpa only [middle,zero_neg] using hl
  have f := step_fixed h x (-v) s.neg neg fix (t := -t) ⟨neg_nonneg.mpr ht0,neg_le.mpr ht.1⟩
  simpa only [step_neg,neg_smul,smul_neg,neg_neg] using f


include h

theorem incident_near (x : D.Apartment) (v : TranslationSpace D.i) :
    ∀ᶠ t : ℝ in 𝓝 0, x ∈ facetClosure D.affineRoots (t • v +ᵥ x) :=
  by
    let _ := D.toValuationBuildingData.metricRootFintype
    let _ := RootTranslationMetric.normedAddCommGroup D.i
    let _ := RootTranslationMetric.normedSpace D.i
    let _ := RootTranslationMetric.finiteDimensional D.i
    let _ := D.toValuationBuildingData.apartmentMetricSpace
    let _ := D.toValuationBuildingData.apartmentNormedAddTorsor
    have cont : Continuous (fun t : ℝ => t • v +ᵥ x) :=
      ((continuous_id (X := ℝ)).smul (continuous_const (y := v))).vadd (continuous_const (y := x))
    have lim : Tendsto (fun t : ℝ => t • v +ᵥ x) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul,zero_vadd] using cont.tendsto 0
    exact lim.eventually (eventually_mem_facetClosure
      h.data.apartment.isAffineRootSystem_affineRoots.finite_bounded_at x)

theorem same_near (x : D.Apartment) (v : TranslationSpace D.i)
    {lam : cocharacterLattice D.S} (s : Signs (P := D) v lam) :
    ∀ᶠ t : ℝ in 𝓝 0, t • v +ᵥ x ∈ facetClosure D.affineRoots (t • step D lam +ᵥ x) := by
  filter_upwards [incident_near h x v,incident_near h x (step D lam)] with t ft gt
  intro ψ hψ
  right
  by_cases zero : ψ x = 0
  · have mem := linear_mem_derivativeRoots hψ
    rw [h.data.apartment.derivativeRoots_affineRoots] at mem
    obtain ⟨a,eq⟩ := mem
    rw [AffineMap.map_vadd,AffineMap.map_vadd,map_smul,map_smul,zero, vadd_eq_add,vadd_eq_add,
      add_zero,add_zero,smul_eq_mul,smul_eq_mul,sign_mul,sign_mul,← eq,s.root_sign]
  have nz := mt sign_eq_zero_iff.mp zero
  exact ((ft _ hψ).resolve_left nz).symm.trans ((gt _ hψ).resolve_left nz)

theorem near_middle (x : D.Apartment) (v : TranslationSpace D.i) :
    ∀ᶠ t : ℝ in 𝓝 0, middle D.i v ⊓ D.parahoricAt (t • v +ᵥ x) =
      middle D.i v ⊓ D.parahoricAt x := by
  obtain ⟨lam,s⟩ := integral (P := D) v
  filter_upwards [incident_near h x v,same_near h x v s,
    Icc_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with t face eq ht
  rw [← h.tr.standard,← h.tr.standard]
  refine le_antisymm (inf_le_inf_left _ (Connected.incident h.data h.tr face)) ?_
  intro g hg
  have k := (Connected.belongs D).mp hg.2
  exact ⟨hg.1,Connected.incident h.data h.tr eq ((Connected.belongs D).mpr
    ⟨k.1,step_interval h x v s hg.1 k.2 ht⟩)⟩

theorem middle_line (x : D.Apartment) (v : TranslationSpace D.i) (t : ℝ) :
    middle D.i v ⊓ D.parahoricAt (t • v +ᵥ x) =
      middle D.i v ⊓ D.parahoricAt x := by
  let P := fun a : ℝ => middle D.i v ⊓ D.parahoricAt (a • v +ᵥ x)
  have loc : IsLocallyConstant P := by
    intro S
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have lim : Tendsto (fun b : ℝ => b-a) (𝓝 a) (𝓝 0) := by
      simpa only [id_eq,sub_self] using (continuous_id.tendsto a).sub_const a
    filter_upwards [lim.eventually (near_middle h (a • v +ᵥ x) v)] with b hb
    rw [← add_vadd,← add_smul,sub_add_cancel] at hb
    change P b ∈ S
    exact (show P b = P a from hb).symm ▸ (show P a ∈ S from ha)
  simpa only [P,zero_smul,zero_vadd] using loc.apply_eq_of_preconnectedSpace t 0

theorem middle_zero {x y : D.Apartment} {v : TranslationSpace D.i}
    (p : parallel (P := D) v (y -ᵥ x)) :
    middle D.i v ⊓ D.parahoricAt x = middle D.i v ⊓ D.parahoricAt y := by
  have eq := middle_line h x (y -ᵥ x) 1
  rw [one_smul,vsub_vadd] at eq
  have sub := middle_mono p
  ext g
  constructor
  · intro hg
    exact ⟨hg.1,(show g ∈ middle D.i (y -ᵥ x) ⊓ D.parahoricAt y by
      rw [eq];exact ⟨sub hg.1,hg.2⟩).2⟩
  intro hg
  exact ⟨hg.1,(show g ∈ middle D.i (y -ᵥ x) ⊓ D.parahoricAt x by
    rw [← eq];exact ⟨sub hg.1,hg.2⟩).2⟩

end CuspidalInduction.RootMotion
