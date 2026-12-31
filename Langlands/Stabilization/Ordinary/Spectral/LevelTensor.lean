import Langlands.Stabilization.Ordinary.Spectral.CompactContractions
import Langlands.Stabilization.Ordinary.Spectral.TensorCompression
import Langlands.Stabilization.Ordinary.Spectral.HeightFibreTrace

/-! Local compressions of a tensor representation restricted to the level domain. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 250000

open AlgebraicGeometry CategoryTheory MeasureTheory Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Archimedean Langlands.FiniteVectors
open Langlands.Analysis.OperatorIdeals
open scoped CategoryTheory.MonObj Classical CompactlySupported InnerProductSpace

namespace Langlands.Stabilization.Ordinary.Spectral

open KernelRank CentralFibre CentralDatum.Level LocalHeightProduct
attribute [local instance] Measures.haar secondCountableDomain finite_fibre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} {L : A.Level}
    (Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val))

local notation "P" => PlacesPoints F G L.V

/-- A local compact subgroup embeds individually, since it contributes zero height. -/
def Factors.includeCompact (v : L.V) : (Q v).H →* Factors.subgroup Q where
  toFun k := by
    let w : P := Pi.mulSingle v k.val
    have hh : placesHeight F G L.V w = 1 := compact_le L v (Q v).H (Q v).compact k.property
    have hd : w ∈ localDomain L.V A.Z := by
      change placesHeight F G L.V w ∈ (heights A.Z).toSubgroup
      rw [hh]
      exact Subgroup.one_mem _
    refine ⟨⟨w,hd⟩,fun t => ?_⟩
    change w t ∈ (Q t).H
    by_cases ht : t = v
    · subst t; simp [w]
    · simp [w,Pi.mulSingle_eq_of_ne ht]
  map_one' := Subtype.ext (Subtype.ext (Pi.mulSingle_one v))
  map_mul' k h := Subtype.ext (Subtype.ext
    (map_mul (MonoidHom.mulSingle (fun w : L.V => PlaceGroupPoints F G w.val) v) k.val h.val))

theorem Factors.includeCompact_continuous (v : L.V) : Continuous (Factors.includeCompact Q v) :=
  continuous_induced_rng.mpr (continuous_induced_rng.mpr
    ((continuous_mulSingle (A := fun w : L.V => PlaceGroupPoints F G w.val) v).comp
      continuous_subtype_val))

variable (π : L.Unitary.{0}) (τ : ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val))

/-- The equivariance is imposed only for tuples in the level domain. -/
structure LevelTensor extends PureFamily (fun v => ↥(τ v).model.P.space) π.val.model.P.space where
  action : ∀ (g : L.Domain) y, UnitaryOrbit.action π.val.model g (tensor y) =
    tensor fun v => UnitaryOrbit.action (τ v).model (g.val v) (y v)

namespace LevelTensor

variable {π τ} (p : LevelTensor π τ)

private theorem slot (v : L.V) (y : ∀ w, (τ w).model.P.space) (k : (Q v).H)
    (z : (τ v).model.P.space) :
    UnitaryOrbit.action π.val.model (Factors.includeCompact Q v k).val
        (p.tensor.toContinuousLinearMap y v z) =
      p.tensor.toContinuousLinearMap y v (UnitaryOrbit.action (τ v).model k.val z) := by
  change UnitaryOrbit.action π.val.model _ (p.tensor (Function.update y v z)) =
    p.tensor (Function.update y v _)
  rw [p.action]
  apply congrArg p.tensor
  funext w
  change UnitaryOrbit.action (τ w).model ((Pi.mulSingle v k.val : P) w)
    (Function.update y v z w) = _
  by_cases hw : w = v
  · subst w; simp
  · simp [Pi.mulSingle_eq_of_ne hw, Function.update_of_ne hw]

private theorem adjoint_intertwines {H B : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : H →L[ℂ] B) (u : H →L[ℂ] H) (v : B →L[ℂ] B)
    (hu : ∀ x y, ⟪u x,u y⟫_ℂ = ⟪x,y⟫_ℂ) (hs : Function.Surjective u)
    (hv : ∀ x y, ⟪v x,v y⟫_ℂ = ⟪x,y⟫_ℂ) (he : ∀ x, v (T x) = T (u x)) (x : B) :
    T.adjoint (v x) = u (T.adjoint x) := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨b,rfl⟩ := hs z
  rw [hu, T.adjoint_inner_left, ← he, hv, T.adjoint_inner_left]

/-- The adjoint of every partial tensor map intertwines the compact action at its place. -/
theorem contract (v : L.V) (y : ∀ w, (τ w).model.P.space) (k : (Q v).H)
    (x : π.val.model.P.space) :
    (p.tensor.toContinuousLinearMap y v).adjoint
      (UnitaryOrbit.action π.val.model (Factors.includeCompact Q v k).val x) =
    UnitaryOrbit.action (τ v).model k.val ((p.tensor.toContinuousLinearMap y v).adjoint x) := by
  refine adjoint_intertwines _ _ _ (UnitaryOrbit.unitary _ _) ?_
    (UnitaryOrbit.unitary _ _) (slot Q p v y k) x
  intro z
  refine ⟨UnitaryOrbit.action (τ v).model k.val⁻¹ z,?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

variable (τ)

def image (f : C_c(L.Domain, ℂ)) (v : L.V) : Submodule ℂ (τ v).model.P.space :=
  localImage f (Factors.includeCompact Q v) ((UnitaryOrbit.action (τ v).model).comp (Q v).H.subtype)

theorem image_finite (f : C_c(L.Domain, ℂ)) (hf : IsFiniteVector (left (Factors.subgroup Q))
    (f : L.Domain → ℂ)) (v : L.V) (ha : IsAdmissibleGKModule
      (linearRepresentation ((UnitaryOrbit.action (τ v).model).comp (Q v).H.subtype))) :
    FiniteDimensional ℂ (image Q τ f v) :=
  localImage_finite _ _ _ (Factors.includeCompact_continuous Q v) hf ha

variable {τ} [LocallyOfFiniteType G.X.hom] (m : L.Measures)
    (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure]

/-- The same spaces suffice for every height and every middle function. -/
theorem supported (f b : C_c(L.Domain, ℂ)) (g : L.Domain) (x : π.val.model.P.space) :
    p.toPureFamily.Supported (image Q τ f)
      (π.val.integratedLinear (fibreMeasure L dy g) (outerProduct m f b) x) := by
  have := m.lc
  intro v y
  exact mem_localImage f (Factors.includeCompact Q v)
    ((UnitaryOrbit.action (τ v).model).comp (Q v).H.subtype) π.val _ (left_fibre L dy Q g)
    m.dg b (UnitaryOrbit.involution f) (p.tensor.toContinuousLinearMap y v).adjoint.toLinearMap
    (p.contract Q v y) x

variable {I : L.V → Type} [∀ v, Fintype (I v)]

/-- Compute the trace of the fibre operator on a tensor grid. -/
theorem trace_grid (f b : C_c(L.Domain, ℂ)) (g : L.Domain)
    [∀ v, FiniteDimensional ℂ (image Q τ f v)]
    (e : ∀ v, OrthonormalBasis (I v) ℂ (image Q τ f v)) :
    let w := p.toPureFamily.grid (image Q τ f) e
    let T := π.val.integratedLinear (fibreMeasure L dy g) (outerProduct m f b)
    IsTraceClass T ∧ operatorTrace T = ∑ j, ⟪w j,T (w j)⟫_ℂ :=
  p.toPureFamily.trace _ e _ (supported Q p m dy f b g)

end LevelTensor
end Langlands.Stabilization.Ordinary.Spectral
