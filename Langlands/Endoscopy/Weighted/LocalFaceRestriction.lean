import Langlands.Endoscopy.Weighted.LocalFaceCell
import Langlands.GroupScheme.Dynamic.CommutingRefinements
import Langlands.GroupScheme.Dynamic.NormalizedLimits
import Langlands.GroupScheme.Dynamic.OppositeCellContraction

/-! # Restriction of rational chamber heights to the face Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard RationalLie
open scoped ValuativeRel CategoryTheory.MonObj Pointwise RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace LocalLevi

attribute [local instance] affine_cell affine_cell_source finiteType_cell

variable (ν ξ : cocharacterLattice C.P.torus)

/-- Rational points of the Levi of a direction, as an ambient subgroup. -/
abbrev faceGroup : Subgroup (rationalPoints C.G) :=
  (Dynamic.centralizer (C.torusMap ν)).rationalPoints

theorem faceGroup_eq (he : (C.direction ν).zeros = (C.direction ξ).zeros) :
    C.faceGroup ν = C.faceGroup ξ :=
  le_antisymm (C.centralizer_le ν ξ he.le _) (C.centralizer_le ξ ν he.ge _)

theorem faceGroup_range (h : C.Integral) :
    (rationalPoints.map (C.B.cellLeviHom (C.modelVector h ν))).range = C.faceGroup ν := by
  change (SubgroupFunctor.range (C.B.cellLeviHom (C.modelVector h ν))).rationalPoints = _
  rw [(C.B.isRepresentedBy_cellLeviHom _).2, C.generic_modelVector]

theorem faceGroup_integral (h : C.Integral) {g n : rationalPoints C.G}
    (hg : g ∈ C.faceGroup ν) (hn : n ∈ C.radical ν) (hk : g * n ∈ C.B.integralPoints) :
    g ∈ C.B.integralPoints := by
  rw [← C.faceGroup_range ν h] at hg
  obtain ⟨m, rfl⟩ := hg
  unfold radical at hn
  rw [← C.generic_modelVector h ν] at hn
  exact (cellDecomposition C.B _ C.redG C.special).integral m n hn hk

/-- In a refining chart the radical factor may be taken in the face Levi
when the argument belongs to that Levi. -/
theorem chart_factor_faceGroup (h : C.Integral) (hs : S ⊆ (C.direction ν).zeros)
    (a : C.refinements ν) {g : rationalPoints C.G} (hg : g ∈ C.faceGroup ν) :
    ∃ m : rationalPoints C.M, ∃ z ∈ C.faceGroup ν, z ∈ C.radical (C.chartVector a.val) ∧
      ∃ k ∈ C.B.integralPoints, g = rationalPoints.map C.i m * z * k := by
  obtain ⟨m, n, hn, k, hk, he⟩ := C.chart_factor a.val g
  have ha := a.property
  rw [C.chart_range] at ha
  have hp := ha _ (Dynamic.unipotent_le_parabolic _ _ hn)
  obtain ⟨z, hz, t, ht, hzt⟩ := Dynamic.exists_centralizer_mul_unipotent _ hp
  have hu : z ∈ C.radical (C.chartVector a.val) := by
    rw [← hzt] at hn
    simpa only [mul_inv_cancel_right] using
      (C.radical (C.chartVector a.val)).mul_mem hn
        ((C.radical (C.chartVector a.val)).inv_mem (C.radical_le _ _ ha ht))
  let l := rationalPoints.map C.i m * z
  have hl : l ∈ C.faceGroup ν := (C.faceGroup ν).mul_mem
    (FaceChart.levi_le hs _ (show rationalPoints.map C.i m ∈
      (SubgroupFunctor.range C.i).rationalPoints from ⟨m, rfl⟩)) hz
  have hi : g⁻¹ * l ∈ C.B.integralPoints := by
    apply C.faceGroup_integral ν h ((C.faceGroup ν).mul_mem ((C.faceGroup ν).inv_mem hg) hl) ht
    have eq : l * t * k = g := by rw [he, ← hzt, ← mul_assoc]
    rw [mul_assoc, ← eq, mul_inv_rev, inv_mul_cancel_right]
    exact C.B.integralPoints.inv_mem hk
  refine ⟨m, z, hz, hu, (g⁻¹ * l)⁻¹, C.B.integralPoints.inv_mem hi, ?_⟩
  change g = l * _
  rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- Refining a second face by the original chart retains the chart's
unipotent radical inside the second Levi. -/
theorem exists_refining_height (hs : S ⊆ (C.direction ξ).zeros)
    (a : Fin (C.parabolics.n + 1)) :
    ∃ b : C.refinements ξ, ∀ n ∈ C.faceGroup ξ, n ∈ C.radical (C.chartVector a) →
      (C.parabolics.chart b.val).height n = 0 := by
  let τ := C.torusMap (C.chartVector a)
  have hτ : SubgroupFunctor.range τ ≤ Dynamic.centralizer (C.torusMap ξ) :=
    Dynamic.range_comp_le_centralizer_comp (C := C.P.torus) (C.P.inclusion ≫ C.i) _ _
  obtain ⟨ψ, hp, hz, -, hu, -⟩ := Dynamic.exists_commuting_refinement _ _ hτ
  have hc : (Dynamic.centralizer ψ).IsRepresentedBy C.i := by
    have ha := (C.centralizer_iff _).mpr (C.chart_zeros a)
    refine ⟨ha.1, ?_⟩
    rw [hz]
    apply SubgroupFunctor.ext
    intro T
    change _ = _ ⊓ (Dynamic.centralizer (C.torusMap (C.chartVector a))).carrier T
    rw [← ha.2, inf_eq_right.mpr (FaceChart.levi_le hs T)]
  let N := fixedLeviParabolicModel C.redG ψ hc
  obtain ⟨b, hb⟩ := C.parabolics.complete N.P N.p N.l N.parabolic N.levi N.comp
  have hpar := hb.trans N.parabolic_rep.2
  refine ⟨⟨b, hpar.le.trans hp⟩, fun n hn hn' => ?_⟩
  have hun : n ∈ (Dynamic.unipotent ψ).rationalPoints := by
    change n ∈ (↑((Dynamic.unipotent ψ).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F))))) : Set (rationalPoints C.G))
    rw [hu]
    exact ⟨n, ⟨hn, hn'⟩, 1, Subgroup.one_mem _, mul_one _⟩
  let P := C.parabolics.chart b
  let f := hc.liftOfLE ψ (Dynamic.range_le_centralizer ψ)
  have hf : (f ≫ P.l) ≫ P.p = ψ := by
    rw [Category.assoc, P.inclusion]
    exact hc.liftOfLE_comp _ _
  have hmem : n ∈ (rationalPoints.map P.p).range := by
    change n ∈ (SubgroupFunctor.range (C.parabolics.chart b).p).rationalPoints
    rw [hpar]
    exact Dynamic.unipotent_le_parabolic _ _ hun
  simpa only [mul_one, LocalParabolic.height_one] using
    P.height_unipotent_mul (f ≫ P.l) (hf.symm ▸ hun) hmem 1

theorem exists_refining_height_eq (h : C.Integral) (hs : S ⊆ (C.direction ν).zeros)
    (he : (C.direction ν).zeros = (C.direction ξ).zeros)
    {g : rationalPoints C.G} (hg : g ∈ C.faceGroup ν) (a : C.refinements ν) :
    ∃ b : C.refinements ξ, (C.parabolics.chart b.val).height g =
      (C.parabolics.chart a.val).height g := by
  obtain ⟨m, z, hz, hu, k, hk, rfl⟩ := C.chart_factor_faceGroup ν h hs a hg
  obtain ⟨b, hb⟩ := C.exists_refining_height ξ (he ▸ hs) a.val
  rw [C.faceGroup_eq ν ξ he] at hz
  refine ⟨b, ?_⟩
  rw [LocalParabolic.height_mul_of_mem_integralPoints _ _ hk,
    LocalParabolic.height_mul_of_mem_integralPoints _ _ hk, LocalParabolic.height_mul,
    LocalParabolic.height_mul, hb z hz hu, C.height_radical a.val hu]

end LocalLevi

namespace LocalLieFamily

variable {C} (U : LocalLieFamily C e) (h : C.Integral) (ν ξ : cocharacterLattice C.P.torus)

include h in
/-- On the Levi the projected volume only depends on the zero roots. -/
theorem faceWeight_eq_of_mem (hs : S ⊆ (C.direction ν).zeros)
    (he : (C.direction ν).zeros = (C.direction ξ).zeros)
    {g : rationalPoints C.G} (hg : g ∈ C.faceGroup ν) :
    U.faceWeight ν g = U.faceWeight ξ g := by
  unfold faceWeight
  rw [he]
  unfold pairedProjectedWeight arthurWeight
  congr 2
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := C.exists_refining_height_eq ν ξ h hs he hg a
    exact ⟨b, by simp only [hb]⟩
  · rintro ⟨b, rfl⟩
    rw [C.faceGroup_eq ν ξ he] at hg
    obtain ⟨a, ha⟩ := C.exists_refining_height_eq ξ ν h (he ▸ hs) he.symm hg b
    exact ⟨a, by simp only [ha]⟩

end LocalLieFamily
end Langlands.Endoscopy.Weighted
