import Langlands.Covering.KazhdanPatterson.KPTraceRealUnipotentConvolution
import Langlands.Covering.KazhdanPatterson.KPTraceSpinReflection
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-! # Coordinate reflections on lifted positive triangular elements -/

noncomputable section
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global.RankinSelbergGlobal.RealIwasawa
open MeasureTheory MeasureTheory.Measure Matrix

variable {m : ℕ}
local notation "GL" => Langlands.GeneralLinear m ℝ
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)
local notation "P" => ((A) × N)

/-- The coordinate reflection as a general linear element. -/
def realReflectionGL (i : Fin m) : GL :=
  ⟨realSpinReflection i, realSpinReflection i, realSpinReflection_sq i, realSpinReflection_sq i⟩

@[simp] theorem realReflectionGL_sq (i : Fin m) : realReflectionGL i * realReflectionGL i = 1 :=
  Units.ext (realSpinReflection_sq i)

theorem realReflectionGL_torus (i : Fin m) (t : A) :
    realReflectionGL i * torus t = torus t * realReflectionGL i := by
  apply Units.ext
  simp only [Units.val_mul, realReflectionGL, realSpinReflection, torus_val, diagonal_mul_diagonal]
  simp [mul_comm]

private def reflectUpper (i : Fin m) (u : N) : N := by
  refine ⟨realReflectionGL i * u.val * realReflectionGL i, ?_, ?_⟩
  · have hd : BlockTriangular (realSpinReflection i) id := blockTriangular_diagonal _
    exact (hd.mul u.2.1).mul hd
  · intro a
    change ((realSpinReflection i * u.val.val * realSpinReflection i) a a) = 1
    rw [realSpinReflection, mul_diagonal, diagonal_mul, u.2.2 a]
    split <;> simp

private theorem reflectUpper_twice (i : Fin m) (u : N) : reflectUpper i (reflectUpper i u) = u := by
  apply Subtype.ext
  change realReflectionGL i * (realReflectionGL i * u.val * realReflectionGL i) * realReflectionGL i = _
  rw [← mul_assoc, ← mul_assoc, realReflectionGL_sq, one_mul, mul_assoc, realReflectionGL_sq, mul_one]

private theorem continuous_reflectUpper (i : Fin m) : Continuous (reflectUpper i) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- The involution of the unipotent group induced by one coordinate reflection. -/
def reflectionUpperEquiv (i : Fin m) : N ≃ₜ* N where
  toFun := reflectUpper i
  invFun := reflectUpper i
  left_inv := reflectUpper_twice i
  right_inv := reflectUpper_twice i
  continuous_toFun := continuous_reflectUpper i
  continuous_invFun := continuous_reflectUpper i
  map_mul' u v := by
    apply Subtype.ext
    let d := realReflectionGL i
    have hd : d * d = 1 := realReflectionGL_sq i
    change d * (u.val * v.val) * d = (d * u.val * d) * (d * v.val * d)
    simp only [mul_assoc, ← mul_assoc d d, hd, one_mul]

theorem reflectionUpperEquiv_val (i : Fin m) (u : N) :
    (reflectionUpperEquiv i u).val = realReflectionGL i * u.val * realReflectionGL i := rfl

private instance : SecondCountableTopology N :=
  (upperEntryCoordinates m (K := ℝ)).secondCountableTopology
private instance : LocallyCompactSpace N :=
  (upperEntryCoordinates m (K := ℝ)).isClosedEmbedding.locallyCompactSpace

theorem reflectionUpperEquiv_map [MeasurableSpace (upperUnipotent m ℝ)]
    [BorelSpace (upperUnipotent m ℝ)] (ν : Measure (upperUnipotent m ℝ)) [ν.IsHaarMeasure]
    (i : Fin m) : ν.map (reflectionUpperEquiv i) = ν := by
  let e := reflectionUpperEquiv i
  have he : e.trans e = ContinuousMulEquiv.refl N := by
    ext u : 1
    exact reflectUpper_twice i u
  have hc : mulEquivHaarChar e = 1 := by
    have h : mulEquivHaarChar e * mulEquivHaarChar e = 1 := by
      rw [← mulEquivHaarChar_trans, he, mulEquivHaarChar_refl]
    apply NNReal.coe_injective
    apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
    rw [← NNReal.coe_mul, ← NNReal.coe_mul, h, one_mul]
  simpa only [hc, one_smul] using mulEquivHaarChar_smul_map ν e

namespace RealTriangularLift
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (D : RealTriangularLift m G)

theorem lift_reflection (hp : IsCoveringMap D.proj) {i : Fin m} {d : G}
    (hd : D.proj d = realReflectionGL i) (t : A) (u : N) :
    d * D.lift (t, u) = D.lift (t, reflectionUpperEquiv i u) * d := by
  let : ContractibleSpace P := ((Homeomorph.refl (Fin m → ℝ)).prodCongr
    (upperEntryCoordinates m (K := ℝ))).contractibleSpace
  let f := fun x : P => d * D.lift x
  let g := fun x : P => D.lift (x.1, reflectionUpperEquiv i x.2) * d
  have hf : Continuous f := continuous_const.mul D.continuous_lift
  have hg : Continuous g := (D.continuous_lift.comp (continuous_fst.prodMk
    ((reflectionUpperEquiv i).continuous.comp continuous_snd))).mul continuous_const
  have he : D.proj ∘ f = D.proj ∘ g := by
    funext x
    simp only [Function.comp_apply, f, g, map_mul, hd, D.proj_lift, reflectionUpperEquiv_val]
    rw [← mul_assoc, realReflectionGL_torus, mul_assoc, mul_assoc, mul_assoc,
      realReflectionGL_sq, mul_one]
  have h₁ : f (0, 1) = g (0, 1) := by simp only [f, g, map_one, D.lift_one, mul_one, one_mul]
  exact congrFun (hp.eq_of_comp_eq hf hg he _ h₁) (t,u)

theorem average_reflection [MeasurableSpace (upperUnipotent m ℝ)]
    [BorelSpace (upperUnipotent m ℝ)] (ν : Measure (upperUnipotent m ℝ)) [ν.IsHaarMeasure]
    (hp : IsCoveringMap D.proj) {i : Fin m} {d : G} (hd : D.proj d = realReflectionGL i)
    (F : G → ℂ) (hF : ∀ g, F (d * g) = F (g * d)) {a b : G} (hab : d * a = b * d) (t : A) :
    D.average ν (fun g => F (b * g)) t = D.average ν (fun g => F (a * g)) t := by
  have he (u : N) : F (a * D.lift (t, u)) = F (b * D.lift (t, reflectionUpperEquiv i u)) := by
    have h := hF (a * D.lift (t, u) * d⁻¹)
    rw [inv_mul_cancel_right, ← mul_assoc, ← mul_assoc, hab, mul_assoc b,
      D.lift_reflection hp hd, ← mul_assoc b, mul_inv_cancel_right] at h
    exact h.symm
  rw [average, average]
  simp_rw [he]
  have hc : Topology.IsClosedEmbedding (reflectionUpperEquiv i) :=
    (reflectionUpperEquiv i).toHomeomorph.isClosedEmbedding
  rw [← hc.integral_map (f := fun u => F (b * D.lift (t,u))), reflectionUpperEquiv_map]

end RealTriangularLift
end Langlands.KazhdanPatterson
