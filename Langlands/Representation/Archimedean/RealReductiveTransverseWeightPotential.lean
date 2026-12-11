import Langlands.Algebra.ReductiveAdjointTransverseDeterminant
import Langlands.Representation.Archimedean.RealAdjointTransverseWeightPotential

/-! # Harmonicity of the transverse weight in a reductive algebra -/

open LieAlgebra Module Submodule
open scoped ContDiff

noncomputable section

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Analysis Langlands.HarmonicAnalysis

private theorem bilinFormLaplacian_comp_orthogonalProjection
    {E C W ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup C] [Module ℝ C]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : (C × W) ≃ₗ[ℝ] E) (P : E →L[ℝ] W)
    (hP : ∀ u v, P (e (u, v)) = v)
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate)
    (BW : LinearMap.BilinForm ℝ W) (hW : BW.Nondegenerate)
    (h₂ : ∀ v w, B (e (0, v)) (e (0, w)) = BW v w)
    (horth : ∀ u v, B (e (u, 0)) (e (0, v)) = 0)
    (bC : Basis ι ℝ C) (bW : Basis κ ℝ W)
    {g : W → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g (P x)) :
    bilinFormLaplacian B hB ((bC.prod bW).map e) (g ∘ P) x =
      bilinFormLaplacian BW hW bW g (P x) := by
  let b := (bC.prod bW).map e
  have hb₁ (i : ι) : b (Sum.inl i) = e (bC i, 0) := by simp [b]
  have hb₂ (i : κ) : b (Sum.inr i) = e (0, bW i) := by simp [b]
  have hd : BW.dualBasis hW bW = (fun i ↦ P (B.dualBasis hB b (Sum.inr i))) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    let d := B.dualBasis hB b (Sum.inr i)
    change BW (P d) (bW j) = _
    have hBd : B d (b (Sum.inr j)) = BW (P d) (bW j) := by
      obtain ⟨⟨u, v⟩, huv⟩ := e.surjective d
      rw [← huv, hb₂, hP, show (u, v) = ((u, 0) : C × W) + (0, v) by simp]
      simp only [map_add, LinearMap.add_apply, horth, h₂, zero_add]
    rw [← hBd]
    simp only [d, LinearMap.BilinForm.apply_dualBasis_left, Sum.inr.injEq]
  obtain ⟨U, hU, hxU, hgU⟩ := hg.contDiffOn' le_rfl (by simp)
  have hgU' : ContDiffOn ℝ 2 g U := by simpa using hgU
  have hpre := hU.preimage P.continuous
  have hF := P.iteratedFDerivWithin_comp_right hgU' hU.uniqueDiffOn hpre.uniqueDiffOn
    (x := x) hxU (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hpre hxU, iteratedFDerivWithin_of_isOpen 2 hU hxU] at hF
  have hsnoc (u v : E) :
      (fun i : Fin 2 ↦ P (Fin.snoc (α := fun _ : Fin 2 ↦ E) (fun _ : Fin 1 ↦ u) v i)) =
        Fin.snoc (fun _ : Fin 1 ↦ P u) (P v) := by
    funext i
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  have hleft (i : ι) :
      iteratedFDeriv ℝ 2 (g ∘ P) x
        (Fin.snoc (fun _ : Fin 1 ↦ B.dualBasis hB b (Sum.inl i)) (b (Sum.inl i))) = 0 := by
    rw [hF, ContinuousMultilinearMap.compContinuousLinearMap_apply, hsnoc, hb₁, hP]
    exact (iteratedFDeriv ℝ 2 g (P x)).map_coord_zero (i := Fin.last 1) (Fin.snoc_last _ _)
  have hright (i : κ) :
      iteratedFDeriv ℝ 2 (g ∘ P) x
        (Fin.snoc (fun _ : Fin 1 ↦ B.dualBasis hB b (Sum.inr i)) (b (Sum.inr i))) =
      iteratedFDeriv ℝ 2 g (P x) (Fin.snoc (fun _ : Fin 1 ↦ BW.dualBasis hW bW i) (bW i)) := by
    rw [hF, ContinuousMultilinearMap.compContinuousLinearMap_apply, hsnoc, hb₂, hP, ← congrFun hd i]
  change bilinFormLaplacian B hB b (g ∘ P) x = _
  simp only [bilinFormLaplacian, Fintype.sum_sum_type, hleft, hright, Finset.sum_const_zero, zero_add]

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

local notation "C" => LieAlgebra.center ℝ L
local notation "D" => LieAlgebra.derivedSeries ℝ L 1

omit [FiniteDimensional ℝ L] in
private theorem bilinForm_center_derived_zero
    (B : LinearMap.BilinForm ℝ L) (hBI : B.lieInvariant L) (z : C) (x : D) :
    B (z : L) (x : L) = 0 := by
  have h : (D : LieSubalgebra ℝ L).toSubmodule ≤ (B (z : L)).ker := by
    rw [coe_derivedSeries_one_eq, span_le]
    rintro _ ⟨u, v, rfl⟩
    change B (z : L) ⁅u, v⁆ = 0
    rw [← neg_eq_zero, ← hBI, show ⁅u, (z : L)⁆ = 0 from z.2 u, map_zero, LinearMap.zero_apply]
  exact h x.2

private theorem nondegenerate_restrict_derived_of_invariant
    [IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)]
    (B : LinearMap.BilinForm ℝ L) (hBI : B.lieInvariant L)
    (hB : B.Nondegenerate) (hBS : B.IsSymm) :
    (B.restrict (D).toSubmodule).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  apply Subtype.ext
  change (x : L) = 0
  apply hB.1
  intro y
  obtain ⟨⟨z, d⟩, rfl⟩ := (centerProdDerivedEquiv (K := ℝ) (L := L)).surjective y
  change B (x : L) ((z : L) + (d : L)) = 0
  rw [map_add, hBS.eq (x : L) (z : L), bilinForm_center_derived_zero B hBI z x]
  rw [zero_add]
  exact hx d

variable {s : L}

local notation "Z" => adjointCentralizer (K := ℝ) s
local notation "sD" => derivedPart (K := ℝ) s
local notation "Zd" => adjointCentralizer (K := ℝ) sD

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

private local instance (priority := 1100) [IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] :
    NormedAddCommGroup Zd := realLieAlgebraNorm Zd
private local instance (priority := 1100) [IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] :
    NormedSpace ℝ Zd := realLieAlgebraNormedSpace Zd
private local instance [IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] :
    MetricSpace Zd := (realLieAlgebraNorm Zd).toMetricSpace
private local instance [IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] :
    UniformSpace Zd := (realLieAlgebraNorm Zd).toMetricSpace.toUniformSpace
private local instance [IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] : TopologicalSpace Zd :=
  (realLieAlgebraNorm Zd).toMetricSpace.toUniformSpace.toTopologicalSpace

variable (s) in
/-- The continuous projection onto the derived component of a real
adjoint centralizer. -/
def realDerivedAdjointCentralizerProjection [IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] :
    Z →L[ℝ] Zd :=
  (derivedAdjointCentralizerProjection s).toContinuousLinearMap

set_option maxHeartbeats 1500000 in
/-- The square-root transverse weight is harmonic on the transverse
invertible locus of a real reductive Lie algebra. -/
theorem bilinFormLaplacian_adjointTransverseWeight_eq_zero_of_radical_eq_center
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hr : LieAlgebra.radical ℝ L = C)
    (B : LinearMap.BilinForm ℝ L) (hBI : B.lieInvariant L) (hB : B.Nondegenerate)
    (hBS : B.IsSymm) (hs : (ad ℝ L s).IsSemisimple) (b : Basis ι ℝ Z)
    {x : Z} (hx : adjointTransverseDeterminant s x ≠ 0) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hBI hB hBS hs
    bilinFormLaplacian (V := Z) BZ hZ b (adjointTransverseWeight s) x = 0 := by
  intro BZ hZ
  let : IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L) := isKilling_centerQuotient hr
  let : IsKilling ℝ D := isKilling_derived_of_radical_eq_center hr
  let BD := B.restrict (D).toSubmodule
  have hBD := nondegenerate_restrict_derived_of_invariant B hBI hB hBS
  have hBDI : BD.lieInvariant D := fun x y z ↦ hBI (x : L) (y : L) (z : L)
  have hBDS : BD.IsSymm := ⟨fun x y ↦ hBS.eq (x : L) (y : L)⟩
  have hsD : (ad ℝ D sD).IsSemisimple := isSemisimple_ad_derivedPart s hs
  let BW : LinearMap.BilinForm ℝ Zd := BD.restrict (Zd).toSubmodule
  let hW := nondegenerate_restrict_adjointCentralizer BD hBDI hBD hBDS hsD
  let e := centerProdDerivedAdjointCentralizerEquiv (K := ℝ) s
  let P := realDerivedAdjointCentralizerProjection s
  let g := adjointTransverseWeight sD
  have hdet (y : Z) : adjointTransverseDeterminant s y = adjointTransverseDeterminant sD (P y) :=
    det_adjointCentralizerTransverseAction_derivedPart s y
  have hxD : adjointTransverseDeterminant sD (P x) ≠ 0 := (hdet x) ▸ hx
  have hg : ContDiffAt ℝ 2 g (P x) := (contDiffAt_adjointTransverseWeight hxD).of_le (by simp)
  have hP (z : C) (y : Zd) : P (e (z, y)) = y :=
    derivedAdjointCentralizerProjection_centerProdDerived s z y
  have h₂ (u v : Zd) : BZ (e (0, u)) (e (0, v)) = BW u v := by
    change B (e (0, u) : L) (e (0, v) : L) = _
    simp only [e, coe_centerProdDerivedAdjointCentralizerEquiv_apply, LieSubmodule.coe_zero, zero_add]
    rfl
  have horth (z : C) (v : Zd) : BZ (e (z, 0)) (e (0, v)) = 0 := by
    change B (e (z, 0) : L) (e (0, v) : L) = 0
    simp only [e, coe_centerProdDerivedAdjointCentralizerEquiv_apply,
      show ((0 : Zd) : D) = 0 from rfl, LieSubmodule.coe_zero, add_zero, zero_add]
    exact bilinForm_center_derived_zero B hBI z (v : D)
  let bC := Module.finBasis ℝ C
  let bW := Module.finBasis ℝ Zd
  have heq : adjointTransverseWeight s = g ∘ P := by
    funext y
    change Real.sqrt |adjointTransverseDeterminant s y| =
      Real.sqrt |adjointTransverseDeterminant sD (P y)|
    rw [hdet]
  have hLap := bilinFormLaplacian_comp_orthogonalProjection (E := Z) (W := Zd) e P hP BZ hZ BW hW
    h₂ horth bC bW hg
  rw [heq, bilinFormLaplacian_basis_independent BZ hZ b ((bC.prod bW).map e), hLap]
  exact bilinFormLaplacian_adjointTransverseWeight_eq_zero (L := D) (s := sD)
    BD hBDI hBD hBDS hsD bW hxD

/-- In the reductive case, the translated slice weight has zero potential
where the transverse action is invertible. -/
theorem realAdjointCentralizerSliceWeight_potential_eq_zero_of_radical_eq_center
    (hr : LieAlgebra.radical ℝ L = C)
    (B : LinearMap.BilinForm ℝ L) (hBI : B.lieInvariant L) (hB : B.Nondegenerate)
    (hBS : B.IsSymm) (hs : (ad ℝ L s).IsSemisimple) {z : Z}
    (hz : adjointTransverseDeterminant s (⟨s, lie_self s⟩ + z) ≠ 0) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hBI hB hBS hs
    bilinFormLaplacianWeightPotential (E := Z) BZ hZ (realAdjointCentralizerSliceWeight s) z = 0 := by
  intro BZ hZ
  let b := Module.finBasis ℝ Z
  let s₀ : Z := ⟨s, lie_self s⟩
  have h := bilinFormLaplacian_adjointTransverseWeight_eq_zero_of_radical_eq_center
    hr B hBI hB hBS hs b hz
  change bilinFormLaplacian (V := Z) BZ hZ b (fun y : Z ↦ adjointTransverseWeight s (s₀ + y)) z /
    realAdjointCentralizerSliceWeight s z = 0
  have he : bilinFormLaplacian (V := Z) BZ hZ b
      (fun y : Z ↦ adjointTransverseWeight s (s₀ + y)) z =
      bilinFormLaplacian (V := Z) BZ hZ b (adjointTransverseWeight s) (s₀ + z) := by
    simp only [bilinFormLaplacian, iteratedFDeriv_comp_add_left]
  rw [he, h, zero_div]

end Langlands.Archimedean
