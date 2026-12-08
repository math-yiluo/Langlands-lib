import Langlands.Covering.CentralCoverAutomorphicForms
import Langlands.Covering.GenuineArchimedeanSeries
import Langlands.Covering.GenuineEnvelopingDerivatives
import Langlands.Global.GeneralLinearInfiniteAdelicEnveloping

/-! # Smoothness and finiteness for covers of the general linear group -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Topology
open Langlands.Global Langlands.Global.GeneralLinearGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints (plotSmoothCenterAction)
open Langlands.Automorphic.GroupSchemeFunctions
  (AdelicDifferentialCommutator AdelicEnvelopingCenter InfinitePlotSmoothFunctions)
open Langlands.Covering.GenuineAutomorphic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

variable {F : Type u} [Field F] [NumberField F] {r : ℕ}

local notation "G" => Langlands.GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)

local instance generalLinearIsAffine : IsAffine (G).X.left :=
  Langlands.GroupScheme.GeneralLinear.isAffine_groupScheme (Fin r) (CommRingCat.of F)

variable {E : Type v} [Group E]
  (π : E →* AdelicGroupPoints F
    (Langlands.GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)))

/-- The projection of a cover of the group-scheme points of `GL_r`, expressed on adelic
matrices. -/
def generalLinearMatrixProjection : E →* AdelicGL F r :=
  (adelicEquiv F r).toMonoidHom.comp π

local notation "p" => generalLinearMatrixProjection (F := F) (r := r) π

theorem infiniteSubgroupPreimage_generalLinear (L : Subgroup (InfiniteAdelicGL F r)) :
    infiniteSubgroupPreimage π (L.comap (infiniteEquiv F r).toMonoidHom) =
      (L.map (AdelicGL.ofInfinite F r).toMonoidHom).comap p := by
  ext e
  simp only [infiniteSubgroupPreimage, Subgroup.mem_comap, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨x, hx, hxe⟩
    refine ⟨infiniteHomeomorph F r x, hx, ?_⟩
    change AdelicGL.ofInfinite F r (infiniteHomeomorph F r x) = p e
    change AdelicGroupPoints.ofInfinite F G x = π e at hxe
    rw [← adelicHomeomorph_ofInfinite, hxe]
    rfl
  · rintro ⟨x, hx, hxe⟩
    refine ⟨(infiniteHomeomorph F r).symm x, ?_, ?_⟩
    · change infiniteHomeomorph F r ((infiniteHomeomorph F r).symm x) ∈ L
      rwa [ContinuousMulEquiv.apply_symm_apply]
    · apply (adelicHomeomorph F r).injective
      change adelicHomeomorph F r
        (AdelicGroupPoints.ofInfinite F G ((infiniteHomeomorph F r).symm x)) = _
      rw [adelicHomeomorph_ofInfinite, ContinuousMulEquiv.apply_symm_apply]
      exact hxe

/-- Compact-finiteness computed with the scheme or matrix compact preimage is the same. -/
theorem isInfiniteSubgroupFinite_generalLinear_iff (φ : E → ℂ) :
    IsInfiniteSubgroupFinite π
      ((standardInfiniteCompact F r).comap (infiniteEquiv F r).toMonoidHom) φ ↔
      IsInfiniteCompactFinite p φ := by
  unfold IsInfiniteSubgroupFinite IsInfiniteCompactFinite
    infiniteCompactPreimage FiniteVectors.IsFiniteVector FiniteVectors.orbitSpan
  rw [infiniteSubgroupPreimage_generalLinear]
  rfl

variable [TopologicalSpace E] {φ : E → ℂ}

/-- An archimedean slice pulls back to the same slice on the scheme points of `GL_r`. -/
theorem isArchimedeanSlice_generalLinear_iff (e : E) (h : InfiniteAdelicGroupPoints F G → ℂ) :
    IsArchimedeanSlice π φ e h ↔ GenuineAutomorphic.IsArchimedeanSlice p φ e
      (fun x => h ((infiniteHomeomorph F r).symm x)) := by
  constructor
  · intro hs
    filter_upwards [hs] with y hy x hxy
    apply hy
    apply (adelicHomeomorph F r).injective
    rw [adelicHomeomorph_ofInfinite, ContinuousMulEquiv.apply_symm_apply]
    exact hxy
  · intro hs
    filter_upwards [hs] with y hy x hxy
    have he : p y = AdelicGL.ofInfinite F r (infiniteHomeomorph F r x) := by
      rw [← adelicHomeomorph_ofInfinite, ← hxy]
      rfl
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hy (infiniteHomeomorph F r x) he

/-- A continuous matrix-smooth function of finite level is smooth for the cover of the
group-scheme points. -/
theorem isSmoothFunction_of_generalLinear (hc : Continuous φ)
    (hs : IsArchimedeanSmooth p φ) (hl : HasFiniteLevel p φ) :
    IsSmoothFunction π φ := by
  refine ⟨hc, ?_, ?_⟩
  · intro e
    obtain ⟨h, hh⟩ := hs e
    refine ⟨(plotSmoothGeneralLinearEquiv F r).symm h, ?_⟩
    apply (isArchimedeanSlice_generalLinear_iff π e _).mpr
    change GenuineAutomorphic.IsArchimedeanSlice p φ e
      (fun x => h.val (infiniteHomeomorph F r ((infiniteHomeomorph F r).symm x)))
    simpa only [ContinuousMulEquiv.apply_symm_apply] using hh
  · let a := (AdelicGroupPoints.infinite F G).toMonoidHom.comp π
    let L : Subgroup E :=
      { carrier := {y | a y = 1 ∧ ∀ e, φ (e * y) = φ e}
        one_mem' := ⟨map_one a, fun e => by rw [mul_one]⟩
        mul_mem' := fun {x y} hx hy =>
          ⟨by rw [map_mul, hx.1, hy.1, mul_one],
            fun e => by rw [← mul_assoc, hy.2, hx.2]⟩
        inv_mem' := fun {x} hx =>
          ⟨by rw [map_inv, hx.1, inv_one],
            fun e => by simpa [mul_assoc] using (hx.2 (e * x⁻¹)).symm⟩ }
    refine ⟨L, ⟨fun y hy => hy.1, ?_⟩, fun y hy => hy.2⟩
    refine ⟨_, hl, ?_⟩
    intro y hy ha
    refine ⟨ha, hy ?_⟩
    change AdelicGroupPoints.infinite F G (π y) = 1 at ha
    change AdelicGL.infinite F r (adelicHomeomorph F r (π y)) = 1
    rw [← infiniteHomeomorph_infinite, ha, map_one]

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d
    (Langlands.GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)).X.hom)
  (hcalc : AdelicDifferentialCommutator F
    (Langlands.GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)) hsmooth)

/-- A finite-dimensional orbit under the center of the matrix enveloping algebra gives
a single finite-codimension ideal that annihilates all plot-smooth slices at the identity. -/
theorem isCenterFinite_of_generalLinear [IsTopologicalGroup E] (hp : IsOpenMap p)
    (hs : IsArchimedeanSmooth p φ) (hf : GenuineAutomorphic.IsCenterFinite p φ) :
    IsCenterFinite hsmooth hcalc π φ := by
  let Z := AdelicEnvelopingCenter F G hsmooth
  let incl := (ArchimedeanGL.centerInclusion F r).comp
    (infiniteCenterEquiv F r hsmooth hcalc).toAlgHom
  let T : Z →ₗ[ℂ] (E → ℂ) := (envelopingDerivativeLinear hp hs).comp incl.toLinearMap
  let J : Ideal Z :=
    { carrier := {z | T z = 0}
      zero_mem' := map_zero T
      add_mem' := fun {x y} hx hy => by
        change T (x + y) = 0
        rw [map_add, show T x = 0 from hx, show T y = 0 from hy, add_zero]
      smul_mem' := fun a z hz => by
        change envelopingDerivative p (incl (a * z)) φ = 0
        change envelopingDerivative p (incl z) φ = 0 at hz
        rw [map_mul, envelopingDerivative_mul hp hs, hz, envelopingDerivative_zero hp] }
  refine ⟨J, ?_, ?_⟩
  · have hJ : J.restrictScalars ℂ = LinearMap.ker T := by
      ext z
      rfl
    rw [hJ]
    let O := Submodule.span ℂ (Set.range fun z : ArchimedeanGL.EnvelopingCenter F r =>
      envelopingDerivative p (ArchimedeanGL.centerInclusion F r z) φ)
    let : FiniteDimensional ℂ O := hf
    let : FiniteDimensional ℂ (LinearMap.range T) :=
      Submodule.finiteDimensional_of_le (S₂ := O) (by
        rintro _ ⟨z, rfl⟩
        exact Submodule.subset_span ⟨infiniteCenterEquiv F r hsmooth hcalc z, rfl⟩)
    exact T.quotKerEquivRange.symm.finiteDimensional
  · intro z hz e h hh
    have hslice := (isArchimedeanSlice_generalLinear_iff π e h.val).mp hh
    change GenuineAutomorphic.IsArchimedeanSlice p φ e
      (plotSmoothGeneralLinearEquiv F r h).val at hslice
    have hz' : envelopingDerivative p (incl z) φ e = 0 :=
      congrFun (show T z = 0 from hz) e
    rw [envelopingDerivative_eq_of_slice hp _ hslice] at hz'
    have he := congrArg (fun h : ArchimedeanGL.SmoothFunctions F r => h.val 1)
      (plotSmoothGeneralLinearEquiv_centerAction F r hsmooth hcalc z h)
    change (plotSmoothGeneralLinearEquiv F r (plotSmoothCenterAction F G hsmooth hcalc z h)).val 1 =
      (ArchimedeanGL.envelopingAction F r (incl z) (plotSmoothGeneralLinearEquiv F r h)).val 1 at he
    rw [plotSmoothGeneralLinearEquiv_apply, map_one] at he
    exact he.trans hz'

end Langlands.Covering.CentralCover
