import Langlands.Analysis.BilinFormLaplacian
import Langlands.Geometry.Manifold.RealAdjointAffineSlice
import Langlands.Representation.Archimedean.RealAdjointSliceQuadraticRadial
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # The quadratic radial formula on a real adjoint centralizer -/

noncomputable section

open Filter Module TopologicalSpace
open scoped ContDiff
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z

private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z

private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace

private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace

private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

omit [FiniteDimensional ℝ L] in
/-- The orthogonal complement of the orbit directions is the adjoint centralizer. -/
theorem orthogonal_adjointRange_eq_centralizer
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate) :
    B.orthogonal P = (Z).toSubmodule := by
  ext z
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  change (∀ p ∈ P, B p z = 0) ↔ ⁅s, z⁆ = 0
  constructor
  · intro hz
    apply hnd.2
    intro p
    have hp := hz ⁅s, p⁆ ⟨p, rfl⟩
    rw [hB, neg_eq_zero] at hp
    exact hp
  · intro hz p hp
    obtain ⟨u, rfl⟩ := hp
    change B ⁅s, u⁆ z = 0
    rw [hB, hz, map_zero, neg_zero]

/-- At an element with semisimple adjoint action, the invariant form is nondegenerate on the
transverse range. -/
theorem nondegenerate_restrict_adjointRange
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) :
    (B.restrict P).Nondegenerate :=
  B.nondegenerate_restrict_of_disjoint_orthogonal hSymm.isRefl
    (by rw [orthogonal_adjointRange_eq_centralizer B hB hnd]
        exact (isCompl_adjointCentralizer_range hs).disjoint.symm)

/-- At an element with semisimple adjoint action, the invariant form is nondegenerate on the
centralizer. -/
theorem nondegenerate_restrict_adjointCentralizer
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (hs : (LieAlgebra.ad ℝ L s).IsSemisimple) :
    (B.restrict (Z).toSubmodule).Nondegenerate :=
  B.nondegenerate_restrict_of_disjoint_orthogonal hSymm.isRefl
    (by rw [← orthogonal_adjointRange_eq_centralizer (s := s) B hB hnd,
          B.orthogonal_orthogonal hnd hSymm.isRefl]
        simpa only [orthogonal_adjointRange_eq_centralizer B hB hnd] using
          (isCompl_adjointCentralizer_range hs).disjoint)

private theorem iteratedFDeriv_comp_centralizerInclusion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : L → E} {x : Z} (hF : ContDiffAt ℝ 2 F (x : L)) (w : Fin 2 → Z) :
    iteratedFDeriv ℝ 2 (fun z : Z ↦ F (z : L)) x w =
      iteratedFDeriv ℝ 2 F (x : L) (fun i ↦ (w i : L)) := by
  let j := realAdjointCentralizerInclusion s
  obtain ⟨U, hU, hx, hF⟩ := hF.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hF
  have hpre := hU.preimage j.continuous
  have hx' : x ∈ j ⁻¹' U := hx
  have hjx : j x ∈ U := hx
  change iteratedFDeriv ℝ 2 (F ∘ j) x w = iteratedFDeriv ℝ 2 F (j x) (fun i ↦ j (w i))
  rw [← iteratedFDerivWithin_of_isOpen 2 hpre hx',
    j.iteratedFDerivWithin_comp_right hF hU.uniqueDiffOn hpre.uniqueDiffOn hjx le_rfl,
    iteratedFDerivWithin_of_isOpen 2 hU hjx]
  rfl

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- On infinitesimally invariant germs, the ambient quadratic operator restricts to the
centralizer quadratic operator plus a first derivative. The drift is characterized by the
logarithmic derivative of the absolute transverse determinant. -/
theorem exists_bilinFormLaplacian_adjointCentralizer
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (b : Basis ι ℝ L) (bZ : Basis κ ℝ Z) {x : Z} (a : P ≃ₗ[ℝ] P)
    (ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x) :
    ∃ v : Z,
      (∀ y : Z, B (v : L) (y : L) =
        deriv (fun t : ℝ ↦ Real.log |adjointTransverseDeterminant s (x + t • y)|) 0) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : L → E},
        ContDiffAt ℝ 2 F (x : L) →
        (∀ u : L, ∀ᶠ z in nhds (x : L), fderiv ℝ F z ⁅u, z⁆ = 0) →
        bilinFormLaplacian B hnd b F (x : L) =
          bilinFormLaplacian (V := Z) (B.restrict (Z).toSubmodule)
            (nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs)
            bZ (fun z : Z ↦ F (z : L)) x + fderiv ℝ (fun z : Z ↦ F (z : L)) x v := by
  let hc := isCompl_adjointCentralizer_range hs
  let d := (Z).toSubmodule.prodEquivOfIsCompl P hc
  let BP := B.restrict P
  let BZ := B.restrict (Z).toSubmodule
  let hP := nondegenerate_restrict_adjointRange B hB hnd hSymm hs
  let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
  let bP := Module.finBasis ℝ P
  let cP := BP.dualBasis hP bP
  let cZ := BZ.dualBasis hZ bZ
  let w := adjointTransverseDrift a bP cP
  let v : Z := (d.symm w).1
  let p : P := (d.symm w).2
  have hw : (v : L) + (p : L) = adjointTransverseDrift a bP cP := d.apply_symm_apply w
  have hortho (p' : P) (y : Z) : B (p' : L) (y : L) = 0 := by
    have hy : (y : L) ∈ B.orthogonal P := by
      rw [orthogonal_adjointRange_eq_centralizer B hB hnd]
      exact y.2
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hy) p' p'.2
  have hdualP (i : Fin (finrank ℝ P)) (p' : P) :
      B (p' : L) (cP i : L) = bP.repr p' i := by
    rw [hSymm.eq]
    exact bilinForm_dualBasis_apply_eq_repr BP hP bP i p'
  refine ⟨v, fun y ↦ ?_, ?_⟩
  · rw [← bilinForm_adjointTransverseDrift_eq_deriv_log B hB hSymm a ha bP cP hdualP y,
      ← hw, map_add, LinearMap.add_apply, hortho, add_zero]
  · intro E _ _ F hF hinv
    let bb := (bZ.prod bP).map d
    let cc := (cZ.prod cP).map d
    have hmap (u : Basis κ ℝ Z) (t : Basis (Fin (finrank ℝ P)) ℝ P)
        (i : κ ⊕ Fin (finrank ℝ P)) :
        ((u.prod t).map d) i = Sum.elim (fun j ↦ (u j : L)) (fun j ↦ (t j : L)) i := by
      rw [Basis.map_apply, Basis.prod_apply]
      cases i with
      | inl i => exact add_zero (u i : L)
      | inr i => exact zero_add (t i : L)
    have hbbZ (i : κ) : bb (Sum.inl i) = (bZ i : L) := hmap bZ bP (Sum.inl i)
    have hbbP (i : Fin (finrank ℝ P)) : bb (Sum.inr i) = (bP i : L) := hmap bZ bP (Sum.inr i)
    have hccZ (i : κ) : cc (Sum.inl i) = (cZ i : L) := hmap cZ cP (Sum.inl i)
    have hccP (i : Fin (finrank ℝ P)) : cc (Sum.inr i) = (cP i : L) := hmap cZ cP (Sum.inr i)
    have hdual : (B.dualBasis hnd bb : κ ⊕ Fin (finrank ℝ P) → L) = cc := by
      apply (B.dualBasis_eq_iff hnd bb cc).2
      rintro (i | i) (j | j)
      · simp only [hbbZ, hccZ, Sum.inl.injEq]
        change BZ (cZ i) (bZ j) = _
        exact BZ.apply_dualBasis_left hZ bZ i j
      · rw [hbbP, hccZ, hSymm.eq, hortho]
        simp
      · rw [hbbZ, hccP, hortho]
        simp
      · simp only [hbbP, hccP, Sum.inr.injEq]
        change BP (cP i) (bP j) = _
        exact BP.apply_dualBasis_left hP bP i j
    have hp : fderiv ℝ F (x : L) (p : L) = 0 := by
      have hh := Filter.Eventually.self_of_nhds (hinv (-(a.symm p : L)))
      rw [neg_lie, lie_skew, ← coe_adjointCentralizerTransverseAction_apply, ← ha] at hh
      simpa using hh
    let j := realAdjointCentralizerInclusion s
    have hv : fderiv ℝ (fun z : Z ↦ F (z : L)) x v = fderiv ℝ F (x : L) (v : L) :=
      DFunLike.congr_fun
        (((hF.differentiableAt (by simp)).hasFDerivAt.comp x j.hasFDerivAt).fderiv) v
    rw [bilinFormLaplacian_basis_independent B hnd b bb]
    simp only [bilinFormLaplacian, hdual, Fintype.sum_sum_type, hbbZ, hbbP, hccZ, hccP]
    rw [sum_iteratedFDeriv_two_transverse_eq hF hinv a ha bP cP, ← hw, map_add, hp, add_zero, hv]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    symm
    refine (iteratedFDeriv_comp_centralizerInclusion hF (Fin.snoc (fun _ ↦ cZ i) (bZ i))).trans ?_
    exact congrArg (iteratedFDeriv ℝ 2 F (x : L))
      (Fin.comp_snoc (fun z : Z ↦ (z : L)) (fun _ : Fin 1 ↦ cZ i) (bZ i))

end Langlands.Archimedean
