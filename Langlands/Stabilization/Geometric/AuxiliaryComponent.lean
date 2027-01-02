import Langlands.Stabilization.Geometric.AuxiliaryProductTests
import Langlands.Stabilization.Geometric.AuxiliaryRealHeight

/-! # Transporting full central tests to a local component -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Pointwise Classical

namespace Langlands.Stabilization.Geometric
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.HeightChart Local.Weighted HarishChandraSchwartz TraceFormula.Ordinary
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.AlgebraicGeometry.PointTopology

section Pullback
variable {X Y : Type*} [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [IsTopologicalGroup Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

/-- A change of group and of coordinates that preserves equality of heights
preserves almost compactness, even if the height spaces themselves differ. -/
theorem ac_pull_equiv (e : X ≃ₜ* Y) (C : HeightChart X A) (D : HeightChart Y B)
    (h : ∀ x y, C.height x = C.height y ↔ D.height (e x) = D.height (e y)) (f : D.ac) :
    f.val ∘ e ∈ C.ac := by
  obtain ⟨K,hK⟩ := f.property.1
  let L : OpenSubgroup X := ⟨K.toSubgroup.comap e.toMulEquiv.toMonoidHom,
    K.val.isOpen.preimage e.continuous⟩
  refine ⟨⟨⟨L,e.toHomeomorph.isClosedEmbedding.isCompact_preimage K.property⟩,?_⟩,fun a => ?_⟩
  · intro x hx y hy z
    simp only [Function.comp_apply, map_mul]
    exact hK _ hx _ hy _
  by_cases ha : ∃ x, C.height x = a
  · obtain ⟨x,rfl⟩ := ha
    have he : C.cut (point (C.height x)) (f.val ∘ e) =
        D.cut (point (D.height (e x))) f.val ∘ e := by
      funext y
      simp only [cut, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, point, h y x]
    rw [he]
    have hf := f.property.2 (D.height (e x))
    exact ⟨hf.1.comp_continuous e.continuous, hf.2.comp_homeomorph e.toHomeomorph⟩
  have he : C.cut (point a) (f.val ∘ e) = 0 := by
    funext y
    simp [cut, point, show C.height y ≠ a from fun hy => ha ⟨y,hy⟩]
  rw [he]
  exact Submodule.zero_mem _
end Pullback

section Support
variable {X Y : Type*} [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

theorem heightSupport_pull_equiv (e : X ≃ₜ* Y) {U : Subgroup X} {Z : Subgroup Y}
    (hz : ∀ x, e x ∈ Z → x ∈ U) {H : X → A} {T : Y → B}
    {p : A → B} (hp : Continuous p) (ht : ∀ x, p (H x) = T (e x))
    {f : Y → ℂ} (hf : f ∈ heightSupport Z T) : f ∘ e ∈ heightSupport U H := by
  intro K hK
  obtain ⟨C,hC,hs⟩ := mem_heightSupport _ _ |>.mp hf _ (hK.image hp)
  refine ⟨_,hC.image e.symm.continuous,?_⟩
  rintro x ⟨hx,hx'⟩
  have hx'' : e x ∈ tsupport f := map_mem_closure e.continuous hx fun _ ha => ha
  obtain ⟨z,hz',y,hy,he⟩ := Set.mem_mul.mp (hs ⟨hx'', H x, hx', ht x⟩)
  exact Set.mem_mul.mpr ⟨e.symm z,hz _ (by simpa),e.symm y,⟨y,hy,rfl⟩,
    by rw [← map_mul,he,e.symm_apply_apply]⟩
end Support

namespace AuxiliaryHeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Component.pointTopology RationalTest.component_affine
  RationalTest.component_finiteType RationalTest.component_group RationalTest.component_hausdorff
  RationalTest.component_locallyCompact RationalTest.component_disconnected twistedPointTotallyDisconnected

variable {k : Type} [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {C : Component k} {Y : StableSpace k}
    {Z : FullCentre Y} {U : Subgroup C.points} {χ : U →* Circle}

/-- An identification of a component with the auxiliary extension, including
its full lifted centre and its character. -/
structure ComponentComparison (C : Component k) (U : Subgroup C.points) (χ : U →* Circle)
    (Z : FullCentre Y) where
  iso : C.G ≅ Y.J
  centre : ∀ x, rationalPoints.map iso.hom x ∈ Z.lifts ↔ x ∈ U
  character : ∀ x : U, Z.ζ ⟨_, (centre x.val).mpr x.property⟩ = χ x

namespace ComponentComparison
variable (a : ComponentComparison C U χ Z)

def points : C.points ≃ₜ* rationalPoints Y.J where
  toMulEquiv := rationalPoints.mapEquiv a.iso
  continuous_toFun := continuous_rationalPointMap k a.iso.hom.hom.hom
  continuous_invFun := continuous_rationalPointMap k a.iso.inv.hom.hom

theorem full_height (x : C.points) :
    valuationReal Y.E.upstairs.isConnectedReductive ((fullValuation Y).height (a.points x)) =
      heightEquiv a.iso (C.padicChart.height x) := by
  rw [valuationReal_height,Component.padicChart_height]
  exact DFunLike.ext _ _ fun ψ => (Endoscopy.localHeight_restrict a.iso.hom x ψ).symm

theorem same_height (x y : C.points) :
    C.padicChart.height x = C.padicChart.height y ↔
      (fullValuation Y).height (a.points x) = (fullValuation Y).height (a.points y) := by
  rw [← (valuationReal_injective Y.E.upstairs.isConnectedReductive).eq_iff,
    a.full_height, a.full_height]
  exact (heightEquiv a.iso).injective.eq_iff.symm

/-- The representative on the component with the intrinsic logarithmic chart. -/
def pull : Z.tests (fullValuation Y) →ₗ[ℂ] centralAc C.padicChart U χ where
  toFun f := ⟨⟨f.val.val ∘ a.points, ac_pull_equiv a.points _ _ a.same_height f.val⟩,by
    apply mem_centralAc.mpr
    intro z x
    change f.val.val (a.points (z.val * x)) = (χ z : ℂ)⁻¹ * f.val.val (a.points x)
    rw [map_mul,← a.character z]
    exact mem_centralAc.mp f.property ⟨_,(a.centre z.val).mpr z.property⟩ (a.points x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Height on the base group of the extension read from the component. -/
def downstairs : RealCharacterDual k C.G →ₗ[ℝ] RealCharacterDual k Y.H :=
  (ambientHeight Y.E.π).comp (heightEquiv a.iso).toLinearMap

theorem downstairs_height (x : C.points) :
    a.downstairs (C.padicChart.height x) = padicHeight Y.H (Y.E.project (a.points x)) := by
  rw [Component.padicChart_height]
  apply DFunLike.ext
  intro ψ
  exact (Endoscopy.localHeight_restrict a.iso.hom x (characterRestrict Y.E.π ψ)).trans
    (Endoscopy.localHeight_restrict Y.E.π (a.points x) ψ)

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
  [AddCommGroup B] [Module ℝ B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [ContinuousSMul ℝ B] [T2Space B] [FiniteDimensional ℝ B]

/-- To transfer the support estimate it suffices that the directions lost
in the new projection are also lost in the bound downstairs. -/
theorem pull_support (p : RealCharacterDual k Y.H →ₗ[ℝ] A)
    (q : RealCharacterDual k C.G →ₗ[ℝ] B)
    (h : LinearMap.ker q ≤ LinearMap.ker (p.comp a.downstairs))
    (f : Z.tests (fullValuation Y)) (hf : f.val.val ∈ heightSupport Z.lifts
      (fun x => p (padicHeight Y.H (Y.E.project x)))) :
    (a.pull f).val.val ∈ heightSupport U (fun x => q (C.padicChart.height x)) := by
  let g := ((LinearMap.ker q).liftQ (p.comp a.downstairs) h).comp q.quotKerEquivRange.symm.toLinearMap
  obtain ⟨d,hd⟩ := g.exists_extend
  have he (x) : d (q x) = p (a.downstairs x) := by
    change (d.comp (LinearMap.range q).subtype) ⟨q x, x, rfl⟩ = _
    rw [hd]
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact congrArg ((LinearMap.ker q).liftQ (p.comp a.downstairs) h)
      (LinearMap.quotKerEquivRange_symm_apply_image q x ⟨x,rfl⟩)
  refine heightSupport_pull_equiv a.points (fun x => (a.centre x).mp)
    d.continuous_of_finiteDimensional ?_ hf
  exact fun x => (he _).trans (congrArg p (a.downstairs_height x))

end ComponentComparison
end AuxiliaryHeight
end Langlands.Stabilization.Geometric
