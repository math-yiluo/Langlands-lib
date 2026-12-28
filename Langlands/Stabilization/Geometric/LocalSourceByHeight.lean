import Langlands.Stabilization.Geometric.LocalSourceInterpolation

/-! # Applying compact weighted rows at the height of the argument -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (H : SourceHeight M)
  {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- The part of a compact distribution at a given height. -/
def restrictHeight (M : SourceSpace F) (y : HeightImage M.α) :
    Module.End ℂ (Dist M.tests) :=
  ((sourceComponent M y).comp (sourceOfCompact M)).dualMap

theorem restrictHeight_at {c : H.param.T} {δ : Dist M.tests}
    (h : δ ∈ geometricAt M.tests (classFilter H.parameter.index c)) (y : HeightImage M.α) :
    restrictHeight M y δ = point y (H.height c) • δ := by
  apply LinearMap.ext
  intro x
  have he : δ (sourceComponent M (H.height c) (sourceOfCompact M x)) = δ x := by
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.mem_dualAnnihilator _).mp h
    change ∀ᶠ i in classFilter H.parameter.index c, M.tests.eval i _ = 0
    filter_upwards [(H.loc.eventually_eq c).comap H.parameter.index] with i hi
    change H.height (H.parameter.index i) = H.height c at hi
    rw [map_sub, sourceComponent_eval, sourceOfCompact_eval, H.factors, hi]
    simp [point]
  exact (H.slice c (sourceOfCompact M x) h y).trans
    (congrArg (point y (H.height c) * ·) he)

variable (W : HeightImage M.α → Dist M.tests →ₗ[ℂ] Module.Dual ℂ A)

include H in
theorem finite_rows {δ : Dist M.tests} (hd : δ ∈ sourceGeom M) :
    Function.HasFiniteSupport (fun y => W y (restrictHeight M y δ)) := by
  obtain ⟨S, hs, hS⟩ := sourceGeom_support M H.param.P hd
  rw [H.parameter.supported_eq_sum hs] at hS
  have hm : δ ∈ ⨆ c, geometricAt M.tests (classFilter H.parameter.index c) :=
    (iSup_le fun c => iSup_le fun _ => le_iSup
      (fun c => geometricAt M.tests (classFilter H.parameter.index c)) c) hS
  refine Submodule.iSup_induction (fun c => geometricAt M.tests (classFilter H.parameter.index c))
    (motive := fun d => Function.HasFiniteSupport (fun y => W y (restrictHeight M y d)))
    hm ?_ ?_ ?_
  · intro c d hc
    apply (finite_singleton (H.height c)).subset
    intro y hy
    by_contra hn
    apply hy
    simp [H.restrictHeight_at hc, point, Ne.symm (show y ≠ H.height c from hn)]
  · simp [Function.HasFiniteSupport]
  · intro d e hd he
    simp only [map_add]
    exact hd.add he

/-- Apply the row at each height to that part of the geometric argument. -/
def geometricRows (H : SourceHeight M) (W : HeightImage M.α → Dist M.tests →ₗ[ℂ] Module.Dual ℂ A) :
    sourceGeom M →ₗ[ℂ] Module.Dual ℂ A where
  toFun δ := ∑ᶠ y, W y (restrictHeight M y δ.val)
  map_add' := by
    intro δ d
    simp only [Submodule.coe_add, map_add]
    exact finsum_add_distrib (H.finite_rows W δ.property) (H.finite_rows W d.property)
  map_smul' := by
    intro a δ
    simp only [Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply, smul_finsum]

/-- Extend off the geometric subspace to use the interpolation API.
Only the restriction to geometric arguments is prescribed. -/
def byHeight (H : SourceHeight M) (W : HeightImage M.α → Dist M.tests →ₗ[ℂ] Module.Dual ℂ A) :
    Dist M.tests →ₗ[ℂ] Module.Dual ℂ A :=
  (H.geometricRows W).exists_extend.choose

theorem byHeight_apply {δ : Dist M.tests} (hd : δ ∈ sourceGeom M) :
    H.byHeight W δ = ∑ᶠ y, W y (restrictHeight M y δ) :=
  LinearMap.congr_fun (H.geometricRows W).exists_extend.choose_spec ⟨δ, hd⟩

theorem byHeight_fibre (c : H.Occupied) {δ : Dist M.tests}
    (hd : δ ∈ (H.centre c).distributions) :
    H.byHeight W δ = W (H.height c.val) δ := by
  have hg : δ ∈ sourceGeom M := hd.1
  rw [GermCentre.distributions_eq, regularNear_singleton] at hd
  have hm : δ ∈ geometricAt M.tests (classFilter H.parameter.index c.val) := hd
  rw [H.byHeight_apply W hg, finsum_eq_single _ (H.height c.val)]
  · simp [H.restrictHeight_at hm, point]
  · intro y hy
    simp [H.restrictHeight_at hm, point, Ne.symm hy]

theorem byHeight_row (E : H.Evaluations) (i : M.tests.Index) :
    H.byHeight W (E.row i) = W (H.height (H.parameter.index i)) (E.row i) := by
  apply H.byHeight_fibre W ⟨H.parameter.index i, H.occupied i.val⟩
  rw [GermCentre.distributions_eq, regularNear_singleton]
  exact E.row_mem i

/-- Near a fixed semisimple parameter the choice of row is constant. -/
theorem byHeight_germs (E : H.Evaluations) (L : SourceLevi X M)
    (hg : ∀ y, E.Germs L (W y)) :
    E.Germs L (H.byHeight W) := by
  intro f c
  obtain ⟨x, hx, hr⟩ := hg (H.height c.val) f c
  refine ⟨x, fun δ h hδ => ?_, ?_⟩
  · rw [H.byHeight_fibre W c hδ]
    exact hx δ h hδ
  · erw [sourceRegularNear, eventually_inf_principal, regularNear_singleton] at hr ⊢
    filter_upwards [hr, (H.loc.eventually_eq c.val).comap H.parameter.index] with i hi he hi'
    change H.height (H.parameter.index i) = H.height c.val at he
    rw [H.byHeight_row W E, he]
    exact hi hi'

end Langlands.Stabilization.Geometric.SourceHeight
