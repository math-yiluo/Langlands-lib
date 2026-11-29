import Langlands.Analysis.Local.WeylChartQuotient

/-! # The Lie orbit map and its chart near a point of the centralizer -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Langlands.Analysis.WeylChart

open Metric Set Topology MeasureTheory Langlands.QuotientIntegration
open scoped NNReal

universe u v

variable {F : Type u} [NontriviallyNormedField F]
  {R : Type v} [NormedRing R] [NormedAlgebra F R]

section OrbitMap

/-- The Lie orbit map `(T g, y) ↦ g⁻¹ y g` on cosets of the torus `torusGroup γ` and
points of the centralizer subalgebra of `γ`, when that subalgebra is commutative. -/
def lieOrbitMap {γ : Rˣ} (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a) :
    LeftQuotient (torusGroup γ) × centralizerAlg F γ → R :=
  fun p => descend (torusGroup γ) (fun g : Rˣ => ((g⁻¹ : Rˣ) : R) * (p.2 : R) * (g : R))
    (fun k g => by
      have hk : ((k.val : Rˣ) : R) * (p.2 : R) = (p.2 : R) * ((k.val : Rˣ) : R) :=
        congrArg Subtype.val (hcomm ⟨_, val_mem_centralizerAlg k⟩ p.2)
      have hy : (((k.val)⁻¹ : Rˣ) : R) * (p.2 : R) * ((k.val : Rˣ) : R) = p.2 := by
        rw [mul_assoc, ← hk, ← mul_assoc, Units.inv_mul, one_mul]
      simp only [mul_inv_rev, Units.val_mul]
      rw [show ((g⁻¹ : Rˣ) : R) * (((k.val)⁻¹ : Rˣ) : R) * (p.2 : R) *
          (((k.val : Rˣ) : R) * (g : R)) = ((g⁻¹ : Rˣ) : R) *
          ((((k.val)⁻¹ : Rˣ) : R) * (p.2 : R) * ((k.val : Rˣ) : R)) * (g : R) by
        simp only [mul_assoc], hy]) p.1

@[simp] theorem lieOrbitMap_mk {γ : Rˣ} (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a)
    (g : Rˣ) (y : centralizerAlg F γ) :
    lieOrbitMap hcomm (leftQuotientMap (torusGroup γ) g, y) =
      ((g⁻¹ : Rˣ) : R) * (y : R) * (g : R) := rfl

/-- Right translation of the coset conjugates the value of the Lie orbit map. -/
theorem lieOrbitMap_rightTranslate {γ : Rˣ}
    (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a) (g : Rˣ)
    (p : LeftQuotient (torusGroup γ) × centralizerAlg F γ) :
    lieOrbitMap hcomm (rightTranslate (torusGroup γ) g p.1, p.2) =
      ((g⁻¹ : Rˣ) : R) * lieOrbitMap hcomm p * (g : R) := by
  obtain ⟨q, y⟩ := p
  induction q using Quotient.inductionOn with
  | h x =>
    change (((x * g)⁻¹ : Rˣ) : R) * (y : R) * ((x * g : Rˣ) : R) =
      ((g⁻¹ : Rˣ) : R) * ((((x⁻¹ : Rˣ) : R) * (y : R)) * (x : R)) * (g : R)
    simp only [mul_inv_rev, Units.val_mul, mul_assoc]

end OrbitMap

section Chart

/-- The Lie chart at `y₀`: `(y, s) ↦ (1 + y)(y₀ + s)(1 + y)⁻¹`, with the ring inverse. -/
def lieChart (γ : Rˣ) (y₀ : R) (x : Coord F γ) : R :=
  (1 + (x.1 : R)) * (y₀ + (x.2 : R)) * Ring.inverse (1 + (x.1 : R))

theorem lieChart_zero (γ : Rˣ) (y₀ : R) : lieChart γ y₀ (0 : Coord F γ) = y₀ := by
  simp [lieChart]

/-- The commutator with an element of the centralizer preserves the transverse space. -/
theorem commutator_mem_range_defect {γ : Rˣ} {y₀ : R} (hy₀ : y₀ ∈ centralizerAlg F γ)
    {v : R} (hv : v ∈ LinearMap.range (defect F γ)) :
    v * y₀ - y₀ * v ∈ LinearMap.range (defect F γ) := by
  obtain ⟨w, rfl⟩ := hv
  have hc : (γ : R) * y₀ = y₀ * (γ : R) :=
    (Subalgebra.mem_centralizer_iff F).1 hy₀ _ (Set.mem_singleton _)
  have hc' : ((γ⁻¹ : Rˣ) : R) * y₀ = y₀ * ((γ⁻¹ : Rˣ) : R) := by
    calc ((γ⁻¹ : Rˣ) : R) * y₀ = ((γ⁻¹ : Rˣ) : R) * (y₀ * (γ : R)) * ((γ⁻¹ : Rˣ) : R) := by
          simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = ((γ⁻¹ : Rˣ) : R) * ((γ : R) * y₀) * ((γ⁻¹ : Rˣ) : R) := by rw [hc]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨w * y₀ - y₀ * w, ?_⟩
  simp only [defect_apply]
  calc (γ : R) * (w * y₀ - y₀ * w) * ((γ⁻¹ : Rˣ) : R) - (w * y₀ - y₀ * w)
      = (γ : R) * w * (((γ⁻¹ : Rˣ) : R) * y₀) - ((γ : R) * y₀) * w * ((γ⁻¹ : Rˣ) : R) -
          (w * y₀ - y₀ * w) := by
        rw [hc']; noncomm_ring
    _ = _ := by rw [hc]; noncomm_ring

/-- The commutator with `y₀` on the transverse space: `v ↦ v y₀ - y₀ v`. -/
def transverseAd {γ : Rˣ} {y₀ : R} (hy₀ : y₀ ∈ centralizerAlg F γ) :
    LinearMap.range (defect F γ) →ₗ[F] LinearMap.range (defect F γ) where
  toFun v := ⟨(v : R) * y₀ - y₀ * (v : R), commutator_mem_range_defect hy₀ v.property⟩
  map_add' a b := Subtype.ext (by simp only [Submodule.coe_add]; noncomm_ring)
  map_smul' c a := Subtype.ext (by
    simp only [SetLike.val_smul, RingHom.id_apply, smul_mul_assoc, mul_smul_comm, smul_sub])

@[simp] theorem transverseAd_apply {γ : Rˣ} {y₀ : R} (hy₀ : y₀ ∈ centralizerAlg F γ)
    (v : LinearMap.range (defect F γ)) :
    (transverseAd hy₀ v : R) = (v : R) * y₀ - y₀ * (v : R) := rfl

end Chart

section Derivative

variable [CompleteSpace F] [FiniteDimensional F R]

/-- A point of the centralizer is transversally regular when its commutator is bijective on
the transverse space. -/
def IsTransverselyRegular {γ : Rˣ} {y₀ : R} (hy₀ : y₀ ∈ centralizerAlg F γ) : Prop :=
  Function.Bijective (transverseAd hy₀)

/-- The derivative of the Lie chart at zero, `(y, s) ↦ s + y y₀ - y₀ y`. -/
def lieDerivative {γ : Rˣ} (hγ : IsRegularPosition F γ) {y₀ : R}
    (hy₀ : y₀ ∈ centralizerAlg F γ) (hreg : IsTransverselyRegular hy₀) : Coord F γ ≃L[F] R :=
  ((LinearEquiv.ofBijective (transverseAd hy₀) hreg).prodCongr
    (LinearEquiv.refl F (centralizerAlg F γ))).toContinuousLinearEquiv.trans (coordCLE hγ)

theorem lieDerivative_apply {γ : Rˣ} (hγ : IsRegularPosition F γ) {y₀ : R}
    (hy₀ : y₀ ∈ centralizerAlg F γ) (hreg : IsTransverselyRegular hy₀) (x : Coord F γ) :
    lieDerivative hγ hy₀ hreg x = (x.2 : R) + (x.1 : R) * y₀ - y₀ * (x.1 : R) := by
  change coordCLE hγ (transverseAd hy₀ x.1, x.2) = _
  rw [coordCLE_apply, transverseAd_apply]
  abel

theorem hasStrictFDerivAt_lieChart [CompleteSpace R] {γ : Rˣ} (hγ : IsRegularPosition F γ)
    {y₀ : R} (hy₀ : y₀ ∈ centralizerAlg F γ) (hreg : IsTransverselyRegular hy₀) :
    HasStrictFDerivAt (lieChart γ y₀)
      ((lieDerivative hγ hy₀ hreg : Coord F γ ≃L[F] R) : Coord F γ →L[F] R) 0 := by
  have hQ := ((transverseCLM γ).hasStrictFDerivAt (x := (0 : Coord F γ))).const_add (1 : R)
  have hP := ((centralCLM γ).hasStrictFDerivAt (x := (0 : Coord F γ))).const_add y₀
  have hinv : HasStrictFDerivAt (Ring.inverse : R → R) (-ContinuousLinearMap.id F R)
      (1 + transverseCLM (F := F) γ 0) := by
    rw [map_zero, add_zero]
    convert hasStrictFDerivAt_ringInverse (𝕜 := F) (1 : Rˣ) using 1
    ext x
    simp
  have hI := hinv.comp (0 : Coord F γ) hQ
  have h := (hQ.mul' hP).mul' hI
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearEquiv.coe_coe, lieDerivative_apply]
  simp [Ring.inverse_one]
  abel

end Derivative

end Langlands.Analysis.WeylChart
