import Langlands.Algebra.ComplexifiedNestedCartan
import Langlands.Representation.Archimedean.RealAdjointCentralizerWeightHarmonic

/-! # Vanishing of the adjoint transverse weight potential -/

open LieAlgebra Module Set TensorProduct TopologicalSpace
open scoped ContDiff TensorProduct Topology

noncomputable section

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.HarmonicAnalysis

private theorem lieInvariant_bilinForm_baseChange {K A L : Type*}
    [Field K] [Field A] [Algebra K A] [LieRing L] [LieAlgebra K L]
    {B : LinearMap.BilinForm K L} (hB : B.lieInvariant L) :
    (B.baseChange A).lieInvariant (A ⊗[K] L) := by
  intro x y z
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [add_lie, map_add, LinearMap.add_apply, hx, hx', neg_add]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [lie_add, map_add, LinearMap.add_apply, hy, hy', neg_add]
    | tmul b y =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' =>
        simp only [lie_add, map_add, hz, hz', neg_add]
      | tmul c z =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.BilinForm.baseChange_tmul,
          Algebra.smul_def, hB x y z, map_neg, neg_mul, mul_assoc]
        rw [mul_left_comm a b c]

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "LC" => ℂ ⊗[ℝ] L
local notation "oneTensor" y => TensorProduct.tmul ℝ (1 : ℂ) y
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

variable (s) in
/-- The open set in the centralizer on which the transverse adjoint action
has nonzero determinant. -/
def adjointTransverseInvertibleSet : Opens Z where
  carrier := {t | adjointTransverseDeterminant s t ≠ 0}
  is_open' := isOpen_ne_fun (contDiff_adjointTransverseDeterminant s).continuous continuous_const

variable [IsKilling ℝ L]

local instance : IsKilling ℂ (ℂ ⊗[ℝ] L) := LieCentralRadical.isKilling_baseChange

set_option maxHeartbeats 1500000 in
private theorem bilinFormLaplacian_adjointTransverseWeight_eq_zero_of_regular
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ L) (hBI : B.lieInvariant L) (hB : B.Nondegenerate)
    (hBS : B.IsSymm) (hs : (ad ℝ L s).IsSemisimple) (b : Basis ι ℝ Z)
    {t : Z} (hx : adjointTransverseDeterminant s t ≠ 0)
    (ht : LieAlgebra.IsRegular ℂ ((1 : ℂ) ⊗ₜ[ℝ] t)) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hBI hB hBS hs
    bilinFormLaplacian (V := Z) BZ hZ b (adjointTransverseWeight s) t = 0 := by
  intro BZ hZ
  let tC : LC := oneTensor (t : L)
  let H := adjointCentralizer (K := ℂ) tC
  have hUnit : IsUnit (adjointCentralizerTransverseAction s t) := by
    rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hx
  let : H.IsCartanSubalgebra := isCartanSubalgebra_complexifiedAdjointCentralizer t hs hUnit ht
  have htS : (ad ℝ Z t).IsSemisimple := isSemisimple_ad_of_complexifiedCartanCentralizer t
  let W := adjointCentralizer (K := ℝ) t
  let bW := Module.finBasis ℝ W
  let e := complexifiedNestedAdjointCentralizerEquiv t hs hUnit
  let c := (Algebra.TensorProduct.basis ℂ bW).map e
  let J : W →ₗ[ℝ] H := (e.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ W 1)
  have hJ (y : W) : (J y : LC) = oneTensor ((y : Z) : L) :=
    coe_complexifiedNestedAdjointCentralizerEquiv_tmul t hs hUnit 1 y
  have hJb (i : Fin (finrank ℝ W)) : J (bW i) = c i := by
    simp only [J, c, LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
      LinearEquiv.coe_coe, Basis.map_apply, Algebra.TensorProduct.basis_apply]
  have hu : (oneTensor s) ∈ H := by
    change ⁅oneTensor (t : L), oneTensor s⁆ = 0
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, ← lie_skew,
      (mem_adjointCentralizer_iff s (t : L)).mp t.2, neg_zero, tmul_zero]
  have hv : tC ∈ H := (mem_adjointCentralizer_iff tC tC).mpr (lie_self tC)
  let BC := B.baseChange ℂ
  have hBC (v w : W) : BC (J v : LC) (J w : LC) = (BZ (v : Z) (w : Z) : ℂ) := by
    rw [hJ, hJ, LinearMap.BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one]
    rfl
  have hZI : BZ.lieInvariant Z := fun x y z ↦ hBI (x : L) (y : L) (z : L)
  have hZS : BZ.IsSymm := ⟨fun x y ↦ hBS.eq (x : L) (y : L)⟩
  let BW := BZ.restrict W.toSubmodule
  have hW : BW.Nondegenerate :=
    nondegenerate_restrict_adjointCentralizer BZ hZI hZ hZS htS
  have hmat : LinearMap.BilinForm.toMatrix c (BC.restrict H) =
      (LinearMap.BilinForm.toMatrix bW BW).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply]
    rw [← hJb i, ← hJb j]
    exact hBC (bW i) (bW j)
  have hC : (BC.restrict H).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero c, hmat, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact (algebraMap ℝ ℂ).injective.ne ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bW).mp hW)
  have hCS : BC.IsSymm := LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℂ (LinearMap.BilinForm.isSymm_iff.mp hBS))
  exact bilinFormLaplacian_adjointTransverseWeight_eq_zero_of_cartan t hs htS hx BZ hZ hZS hZI
    b bW BC hC hCS (lieInvariant_bilinForm_baseChange hBI) c hu hv J hJ hJb hBC
    (rootLineForm_ne_zero_on_cartanCentralizer tC)

set_option maxHeartbeats 600000 in
/-- In a semisimple ambient Lie algebra the transverse square-root weight is
harmonic for the restricted invariant form throughout its invertible locus. -/
theorem bilinFormLaplacian_adjointTransverseWeight_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ L) (hBI : B.lieInvariant L) (hB : B.Nondegenerate)
    (hBS : B.IsSymm) (hs : (ad ℝ L s).IsSemisimple) (b : Basis ι ℝ Z)
    {x : Z} (hx : adjointTransverseDeterminant s x ≠ 0) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hBI hB hBS hs
    bilinFormLaplacian (V := Z) BZ hZ b (adjointTransverseWeight s) x = 0 := by
  intro BZ hZ
  let U := adjointTransverseInvertibleSet s
  let F := bilinFormLaplacian (V := Z) BZ hZ b (adjointTransverseWeight s)
  let R : Set U := {t | LieAlgebra.IsRegular ℂ ((1 : ℂ) ⊗ₜ[ℝ] (t : Z))}
  have hD : Dense R := dense_isRegular_one_tmul.preimage U.isOpen.isOpenMap_subtype_val
  have hδ : ContDiffOn ℝ ∞ (adjointTransverseWeight s) U :=
    fun _ hy ↦ (contDiffAt_adjointTransverseWeight hy).contDiffWithinAt
  have hF : ContinuousOn F U := (contDiffOn_bilinFormLaplacian (E := Z) BZ hZ b hδ).continuousOn
  have hclosed : IsClosed {t : U | F t = 0} := isClosed_eq hF.domRestrict continuous_const
  have hsub : R ⊆ {t : U | F t = 0} :=
    fun t ht ↦ bilinFormLaplacian_adjointTransverseWeight_eq_zero_of_regular B hBI hB hBS hs b t.2 ht
  exact (hclosed.closure_subset_iff.mpr hsub) (hD ⟨x, hx⟩)

/-- The zeroth-order potential of the translated slice weight vanishes on
the transverse invertible locus in the semisimple ambient case. -/
theorem realAdjointCentralizerSliceWeight_potential_eq_zero
    (B : LinearMap.BilinForm ℝ L) (hBI : B.lieInvariant L) (hB : B.Nondegenerate)
    (hBS : B.IsSymm) (hs : (ad ℝ L s).IsSemisimple) {z : Z}
    (hz : adjointTransverseDeterminant s (⟨s, lie_self s⟩ + z) ≠ 0) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hBI hB hBS hs
    bilinFormLaplacianWeightPotential (E := Z) BZ hZ (realAdjointCentralizerSliceWeight s) z = 0 := by
  intro BZ hZ
  let b := Module.finBasis ℝ Z
  let s₀ : Z := ⟨s, lie_self s⟩
  have h := bilinFormLaplacian_adjointTransverseWeight_eq_zero B hBI hB hBS hs b hz
  change bilinFormLaplacian (V := Z) BZ hZ b (fun y : Z ↦ adjointTransverseWeight s (s₀ + y)) z /
    realAdjointCentralizerSliceWeight s z = 0
  have he : bilinFormLaplacian (V := Z) BZ hZ b
      (fun y : Z ↦ adjointTransverseWeight s (s₀ + y)) z =
      bilinFormLaplacian (V := Z) BZ hZ b (adjointTransverseWeight s) (s₀ + z) := by
    simp only [bilinFormLaplacian, iteratedFDeriv_comp_add_left]
  rw [he, h, zero_div]

end Langlands.Archimedean
