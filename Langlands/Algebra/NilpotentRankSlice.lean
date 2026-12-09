import Langlands.Algebra.NilpotentNormalEuler
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# A transverse slice to a nilpotent rank stratum

Near an adjoint-nilpotent element, its transverse Euler complement meets
the nilpotent locus of at most the given adjoint rank only at the base point.
-/

noncomputable section

open Filter LieAlgebra Module Topology TopologicalSpace

set_option autoImplicit false

namespace Langlands.Algebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The orbit directions from a fixed source space and the inclusions of a
fixed transverse space, evaluated at `y`. -/
def adjointNormalTransverseMap (P W : Submodule ℝ L) (y : L) : P × W →ₗ[ℝ] L :=
  let a := (LieAlgebra.ad ℝ L y).domRestrict P
  a.coprod W.subtype

@[simp]
theorem adjointNormalTransverseMap_apply (P W : Submodule ℝ L) (y : L) (p : P × W) :
    adjointNormalTransverseMap P W y p = ⁅y, (p.1 : L)⁆ + (p.2 : L) := rfl

private def adjointNormalSourceEquiv {x : L} {P : Submodule ℝ L}
    (hP : IsCompl (LieAlgebra.ad ℝ L x).ker P) : P ≃ₗ[ℝ] (LieAlgebra.ad ℝ L x).range :=
  let A := LieAlgebra.ad ℝ L x
  (A.ker.quotientEquivOfIsCompl P hP).symm.trans A.quotKerEquivRange

/-- At the base point the two complementary decompositions give the
linear equivalence underlying the transverse map. -/
def adjointNormalTransverseEquiv {x : L} {P W : Submodule ℝ L}
    (hP : IsCompl (LieAlgebra.ad ℝ L x).ker P)
    (hW : IsCompl (LieAlgebra.ad ℝ L x).range W) : (P × W) ≃ₗ[ℝ] L :=
  ((adjointNormalSourceEquiv hP).prodCongr (LinearEquiv.refl ℝ W)).trans
    ((LieAlgebra.ad ℝ L x).range.prodEquivOfIsCompl W hW)

theorem adjointNormalTransverseEquiv_apply {x : L} {P W : Submodule ℝ L}
    (hP : IsCompl (LieAlgebra.ad ℝ L x).ker P)
    (hW : IsCompl (LieAlgebra.ad ℝ L x).range W) (p : P × W) :
    adjointNormalTransverseEquiv hP hW p = adjointNormalTransverseMap P W x p := by
  let A := LieAlgebra.ad ℝ L x
  have he (v : P) : (adjointNormalSourceEquiv hP v : L) = A v := by
    change (A.quotKerEquivRange ((A.ker.quotientEquivOfIsCompl P hP).symm v) : L) = A v
    have hv := congrArg (A.ker.quotientEquivOfIsCompl P hP).symm
      (Submodule.quotientEquivOfIsCompl_apply_mk_right hP v)
    rw [LinearEquiv.symm_apply_apply] at hv
    rw [← hv, LinearMap.quotKerEquivRange_apply_mk]
  change (adjointNormalSourceEquiv hP p.1 : L) + (p.2 : L) = _
  rw [he, adjointNormalTransverseMap_apply]
  rfl

variable [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [FiniteDimensional ℝ L]

private theorem continuous_lie_right (v : L) : Continuous (fun y : L => ⁅y, v⁆) := by
  have h := (LieAlgebra.ad ℝ L v).continuous_of_finiteDimensional.neg
  change Continuous (fun y : L => -⁅v, y⁆) at h
  simpa only [lie_skew] using h

private theorem continuous_adjointNormalTransverseMap_apply (P W : Submodule ℝ L) (p : P × W) :
    Continuous (fun y : L => adjointNormalTransverseMap P W y p) := by
  simp only [adjointNormalTransverseMap_apply]
  exact (continuous_lie_right (p.1 : L)).add continuous_const

/-- Nearby adjoint ranks are at least the rank at `x`. If the rank equals
that at `x`, the full adjoint image remains complementary to `W`. -/
theorem eventually_adjointRange_normal {x : L} {W : Submodule ℝ L}
    (hW : IsCompl (LieAlgebra.ad ℝ L x).range W) :
    ∀ᶠ y in 𝓝 x,
      finrank ℝ (LieAlgebra.ad ℝ L x).range ≤ finrank ℝ (LieAlgebra.ad ℝ L y).range ∧
      (finrank ℝ (LieAlgebra.ad ℝ L y).range ≤ finrank ℝ (LieAlgebra.ad ℝ L x).range →
        IsCompl (LieAlgebra.ad ℝ L y).range W) := by
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl (LieAlgebra.ad ℝ L x).ker
  let E := adjointNormalTransverseEquiv hP hW
  let b := Module.finBasis ℝ L
  let T (y : L) := (adjointNormalTransverseMap P W y).comp E.symm.toLinearMap
  let M (y : L) := LinearMap.toMatrix b b (T y)
  have hM : Continuous M := by
    apply continuous_matrix
    intro i j
    simp only [M, LinearMap.toMatrix_apply, T, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact (b.coord i).continuous_of_finiteDimensional.comp
      (continuous_adjointNormalTransverseMap_apply P W (E.symm (b j)))
  have hTx : T x = 1 := by
    apply LinearMap.ext
    intro v
    change adjointNormalTransverseMap P W x (E.symm v) = v
    rw [← adjointNormalTransverseEquiv_apply hP hW]
    exact E.apply_symm_apply v
  have hMx : M x = 1 := by simp [M, hTx]
  have hopen : IsOpen {y : L | (M y).det ≠ 0} :=
    isOpen_ne.preimage hM.matrix_det
  have hx : x ∈ {y : L | (M y).det ≠ 0} := by simp [hMx]
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hdet : IsUnit (LinearMap.toMatrix b b (T y)).det := isUnit_iff_ne_zero.mpr hy
  let e := E.trans (LinearEquiv.ofIsUnitDet hdet)
  let A := LieAlgebra.ad ℝ L x
  let B := LieAlgebra.ad ℝ L y
  let C := B.domRestrict P
  have hC : ∀ p : P × W, e p = C p.1 + (p.2 : L) := by
    intro p
    change adjointNormalTransverseMap P W y (E.symm (E p)) = _
    rw [LinearEquiv.symm_apply_apply]
    exact adjointNormalTransverseMap_apply P W y p
  have hCi : Function.Injective C := by
    intro v w h
    have heq : e (v, 0) = e (w, 0) := by simpa only [hC, Submodule.coe_zero, add_zero] using h
    exact congrArg Prod.fst (e.injective heq)
  have hCr : C.range ≤ B.range := by
    rintro z ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  have hdim : finrank ℝ C.range = finrank ℝ A.range :=
    (LinearEquiv.ofInjective C hCi).symm.finrank_eq.trans (adjointNormalSourceEquiv hP).finrank_eq
  refine ⟨hdim.ge.trans (Submodule.finrank_mono hCr), fun hr => ?_⟩
  have hCB : C.range = B.range := Submodule.eq_of_le_of_finrank_le hCr (hr.trans_eq hdim.symm)
  rw [← hCB]
  apply isCompl_iff.mpr
  constructor
  · rw [Submodule.disjoint_def]
    rintro z ⟨v, rfl⟩ hv
    have heq : e (v, 0) = e (0, ⟨C v, hv⟩) := by
      simp only [hC, Submodule.coe_zero, add_zero, map_zero, zero_add]
    have hv0 : v = 0 := congrArg Prod.fst (e.injective heq)
    rw [hv0, map_zero]
  · rw [codisjoint_iff]
    apply top_unique
    intro z _
    obtain ⟨⟨v, w⟩, rfl⟩ := e.surjective z
    rw [hC]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ w.property

/-- The nilpotent set with adjoint rank at most `r`. -/
def adjointNilpotentRankSet (r : ℕ) : Set L :=
  {y | IsNilpotent (LieAlgebra.ad ℝ L y) ∧ finrank ℝ (LieAlgebra.ad ℝ L y).range ≤ r}

/-- In the adjoint nilpotent cone the adjoint rank bound defines a closed set. -/
theorem isClosed_adjointNilpotentRankSet (r : ℕ) :
    IsClosed (adjointNilpotentRankSet (L := L) r) := by
  classical
  let b := Module.finBasis ℝ L
  let M (y : L) := LinearMap.toMatrixAlgEquiv b (LieAlgebra.ad ℝ L y)
  have hM : Continuous M := by
    apply continuous_matrix
    intro i j
    simp only [M, LinearMap.toMatrixAlgEquiv_apply]
    change Continuous (fun y : L => (b.coord i) ⁅y, b j⁆)
    exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_lie_right (b j))
  have hcone : IsClosed {y : L | IsNilpotent (LieAlgebra.ad ℝ L y)} := by
    have heq : {y : L | IsNilpotent (LieAlgebra.ad ℝ L y)} =
        (fun y => M y ^ finrank ℝ L) ⁻¹' {0} := by
      ext y
      change IsNilpotent (LieAlgebra.ad ℝ L y) ↔ M y ^ finrank ℝ L = 0
      let A := LieAlgebra.ad ℝ L y
      rw [← map_pow, ← map_zero (LinearMap.toMatrixAlgEquiv b),
        (LinearMap.toMatrixAlgEquiv b).injective.eq_iff]
      constructor
      · intro h
        have hh := A.aeval_self_charpoly
        rw [h.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at hh
        exact hh
      · exact fun h => ⟨_, h⟩
    rw [heq]
    exact isClosed_singleton.preimage (hM.pow _)
  have hrank : IsOpen {y : L | r < finrank ℝ (LieAlgebra.ad ℝ L y).range} := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LieAlgebra.ad ℝ L y).range
    exact (eventually_adjointRange_normal hW).mono (fun z hz => lt_of_lt_of_le hy hz.1)
  have hrank' : IsClosed {y : L | finrank ℝ (LieAlgebra.ad ℝ L y).range ≤ r} := by
    simpa only [Set.compl_ofPred, not_lt] using hrank.isClosed_compl
  exact hcone.inter hrank'

omit [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [FiniteDimensional ℝ L] in
private theorem normalEulerDilation_injective {x : L} (d : NilpotentNormalEulerData x) :
    Function.Injective d.dilation := by
  let R : End ℝ d.normal := d.basis.constr ℝ fun i => (d.weight i)⁻¹ • d.basis i
  have hR : R.comp d.dilation = LinearMap.id := by
    apply d.basis.ext
    intro i
    rw [LinearMap.comp_apply, d.dilation_basis_eq, map_smul]
    have hi : R (d.basis i) = (d.weight i)⁻¹ • d.basis i := d.basis.constr_basis _ _ i
    rw [hi, smul_smul, mul_inv_cancel₀ (d.weight_pos i).ne', one_smul, LinearMap.id_apply]
  exact (show Function.LeftInverse R d.dilation from LinearMap.congr_fun hR).injective

/-- On the affine transverse slice at `x`, sufficiently nearby nilpotent
points of rank at most that of `x` have zero transverse coordinate. -/
theorem eventually_eq_zero_of_nilpotent_of_adjointRank_le [IsKilling ℝ L]
    {x : L} (d : NilpotentNormalEulerData x) :
    ∀ᶠ w : d.normal in 𝓝 0, IsNilpotent (LieAlgebra.ad ℝ L (x + (w : L))) →
      finrank ℝ (LieAlgebra.ad ℝ L (x + (w : L))).range ≤
        finrank ℝ (LieAlgebra.ad ℝ L x).range → w = 0 := by
  have hcont : ContinuousAt (fun w : d.normal => x + (w : L)) 0 :=
    (continuous_const.add continuous_subtype_val).continuousAt
  rw [ContinuousAt, Submodule.coe_zero, add_zero] at hcont
  refine (hcont.eventually (eventually_adjointRange_normal d.isCompl_normal)).mono ?_
  intro w hw hn hr
  let y := x + (w : L)
  have hδ : (d.dilation w : L) = y - (1 / 2 : ℝ) • ⁅d.cartan, y⁆ := by
    change (w : L) - (1 / 2 : ℝ) • ⁅d.cartan, (w : L)⁆ = _
    simp only [y, lie_add, d.lie_cartan_eq, smul_add, smul_smul]
    module
  obtain ⟨z, hz⟩ := exists_lie_eq_of_isNilpotent_ad y hn
  have hd : (d.dilation w : L) ∈ (LieAlgebra.ad ℝ L y).range := by
    refine ⟨-z + (1 / 2 : ℝ) • d.cartan, ?_⟩
    change ⁅y, -z + (1 / 2 : ℝ) • d.cartan⁆ = _
    rw [hδ, lie_add, lie_neg, lie_smul, lie_skew z y, hz, ← lie_skew y d.cartan,
      smul_neg, sub_eq_add_neg]
  have hz0 := Submodule.eq_zero_of_coe_mem_of_disjoint (hw.2 hr).disjoint.symm hd
  exact normalEulerDilation_injective d (hz0.trans (map_zero d.dilation).symm)

end Langlands.Algebra
