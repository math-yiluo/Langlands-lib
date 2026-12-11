import Langlands.Algebra.NilpotentRankSlice
import Langlands.Algebra.ReductiveNormalSpace
import Langlands.Representation.Archimedean.RealAdjointCentralizerChartFields
import Langlands.Representation.Archimedean.ReductiveQuadraticDistributionSplit

/-! # Real nilpotent slices with the center held fixed by Euler dilation -/

noncomputable section

open Filter LieAlgebra Module Set TopologicalSpace
open scoped ContDiff Topology
open Langlands.Algebra Langlands.Geometry.Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)]

local notation "Z" => LieSubmodule.toSubmodule (LieAlgebra.center ℝ L)
local notation "S" => derivedSeries ℝ L 1
local notation "S₀" => LieSubmodule.toSubmodule S
local notation "xᴰ" x => derivedPart (K := ℝ) (x : L)

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

variable {d : ℕ} {x : L}

local notation "O" => (Fin d → ℝ)

/-- The affine inclusion of the central and derived normal directions at a
nilpotent point, before translating to that point. -/
def realNilpotentSliceInclusion (W : Submodule ℝ S₀) : Z × W →L[ℝ] L :=
  ((centerAdjoinedNormal (L := L) W).subtype.comp
    (centerAdjoinedNormalEquiv W).toLinearMap).toContinuousLinearMap

@[simp]
theorem realNilpotentSliceInclusion_apply {W : Submodule ℝ S₀} (z : Z) (w : W) :
    realNilpotentSliceInclusion W (z, w) = (z : L) + ((w : S₀) : L) := rfl

/-- Adjoint exponential coordinates on an affine nilpotent slice. The center
is grouped with the orbit variables for normal differentiation. -/
def realNilpotentSlice (b : Fin d → L) (x : L) (W : Submodule ℝ S₀)
    (p : (O × Z) × W) : L :=
  realAdjointAffineSlice b x (realNilpotentSliceInclusion W)
    (ContinuousLinearEquiv.prodAssoc ℝ O Z W p)

@[simp]
theorem realNilpotentSlice_zero (b : Fin d → L) (x : L) (W : Submodule ℝ S₀) :
    realNilpotentSlice b x W 0 = x := by
  simp [realNilpotentSlice, realAdjointAffineSlice, one_apply_eq_self]

omit [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] in
private theorem adjointParameterDirection_at_zero_vector (b : Fin d → L) (q : O) :
    adjointParameterDirection b q 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [adjointParameterDirection]
    change (0 : ℝ) • b 0 + NormedSpace.exp (q 0 • continuousRealLieAdjoint (b 0))
      (adjointParameterDirection (fun i : Fin d ↦ b i.succ) (fun i : Fin d ↦ q i.succ) 0) = 0
    rw [zero_smul, ih, map_zero, add_zero]

private theorem realLieDerivedEulerField_apply (y : L) :
    realLieDerivedEulerField y = (xᴰ y : L) := rfl

private theorem realLieDerivedEulerField_commute_adjoint (z : L) :
    Commute realLieDerivedEulerField (continuousRealLieAdjoint z) := by
  have h (x : L) : continuousRealLieAdjoint z x =
      ((LieAlgebra.ad ℝ S (xᴰ z) (xᴰ x) : S) : L) :=
    LinearMap.congr_fun (ad_eq_comp_derivedPart (K := ℝ) z) x
  apply ContinuousLinearMap.ext
  intro x
  change realLieDerivedEulerField (continuousRealLieAdjoint z x) =
    continuousRealLieAdjoint z (realLieDerivedEulerField x)
  rw [h x, realLieDerivedEulerField_apply, realLieDerivedEulerField_apply, h, derivedPart_coe,
    derivedPart_coe]

private theorem realLieDerivedEulerField_commute_parameterProduct (b : Fin d → L) (q : O) :
    Commute realLieDerivedEulerField (adjointParameterProduct b q) := by
  induction d with
  | zero => exact Commute.one_right _
  | succ d ih =>
    rw [adjointParameterProduct]
    exact ((realLieDerivedEulerField_commute_adjoint (b 0)).smul_right (q 0)).exp_right.mul_right
      (ih _ _)

/-- In a nilpotent slice, the image of the normal Euler field is the
ambient derived Euler field modulo a moving adjoint field. -/
theorem fderiv_realNilpotentSlice_normalEuler
    (b : Fin d → L) (D : NilpotentNormalEulerData (xᴰ x)) (p : ((O × Z) × D.normal)) :
    let F := realNilpotentSlice b x D.normal
    let M := (1 / 2 : ℝ) • adjointParameterProduct b p.1.1 (D.cartan : L)
    fderiv ℝ F p (0, D.dilation p.2) = realLieDerivedEulerField (F p) - ⁅M, F p⁆ := by
  intro F M
  let E := ContinuousLinearEquiv.prodAssoc ℝ O Z D.normal
  let j := realNilpotentSliceInclusion D.normal
  let V := adjointParameterProduct b p.1.1
  let y := x + j (p.1.2, p.2)
  have hF : F = realAdjointAffineSlice b x j ∘ E := rfl
  have hE : fderiv ℝ E p = E.toContinuousLinearMap := E.hasFDerivAt.fderiv
  rw [hF, fderiv_comp _ ((contDiff_realAdjointAffineSlice b x j).differentiable (by simp) _)
    E.differentiableAt, ContinuousLinearMap.comp_apply, hE,
    fderiv_realAdjointAffineSlice]
  change V (j (0, D.dilation p.2)) + ⁅adjointParameterDirection b p.1.1 0, V y⁆ =
    realLieDerivedEulerField (V y) - ⁅M, V y⁆
  rw [adjointParameterDirection_at_zero_vector, zero_lie, add_zero]
  have hP : realLieDerivedEulerField (V y) = V (realLieDerivedEulerField y) :=
    DFunLike.congr_fun (realLieDerivedEulerField_commute_parameterProduct b p.1.1).eq y
  have hM : ⁅M, V y⁆ = V ((1 / 2 : ℝ) • ⁅(D.cartan : L), y⁆) := by
    rw [show M = (1 / 2 : ℝ) • V (D.cartan : L) from rfl, smul_lie, map_smul,
      adjointParameterProduct_map_lie]
  rw [hP, hM, ← map_sub]
  congr 1
  rw [realNilpotentSliceInclusion_apply, Submodule.coe_zero, zero_add]
  have hD (u : D.normal) : ((D.dilation u : S) : L) =
      ((u : S) : L) - (1 / 2 : ℝ) • ⁅(D.cartan : L), ((u : S) : L)⁆ := rfl
  rw [hD, realLieDerivedEulerField_apply]
  have hproj : (xᴰ (j (p.1.2, p.2))) = (p.2 : S) :=
    derivedPart_centerAdjoinedNormalEquiv D.normal p.1.2 p.2
  have had : ⁅(D.cartan : L), y⁆ = (2 : ℝ) • (xᴰ x : L) + ⁅(D.cartan : L), ((p.2 : S) : L)⁆ := by
    rw [show y = x + ((p.1.2 : L) + ((p.2 : S) : L)) from rfl, lie_add, lie_add,
      show ⁅(D.cartan : L), (p.1.2 : L)⁆ = 0 from p.1.2.2 _ , zero_add]
    have he := LinearMap.congr_fun (ad_eq_comp_derivedPart (K := ℝ) (D.cartan : L)) x
    change ⁅(D.cartan : L), x⁆ = (⁅xᴰ (D.cartan : L), xᴰ x⁆ : S) at he
    rw [derivedPart_coe, D.lie_cartan_eq] at he
    rw [he]
    rfl
  rw [had, show (xᴰ y) = (xᴰ x) + (p.2 : S) by
    rw [show y = x + j (p.1.2, p.2) from rfl, map_add, hproj]]
  change _ = (xᴰ x : L) + ((p.2 : S) : L) -
    (1 / 2 : ℝ) • ((2 : ℝ) • (xᴰ x : L) + ⁅(D.cartan : L), ((p.2 : S) : L)⁆)
  module

omit [LieAlgebra.IsKilling ℝ (L ⧸ LieAlgebra.center ℝ L)] [FiniteDimensional ℝ L] in
private theorem mem_rankSet_lieEquiv_iff (φ : L ≃ₗ⁅ℝ⁆ L) (x : L) (r : ℕ) :
    φ x ∈ adjointNilpotentRankSet r ↔ x ∈ adjointNilpotentRankSet r := by
  let e := φ.toLinearEquiv
  let A := LieAlgebra.ad ℝ L x
  let B := LieAlgebra.ad ℝ L (φ x)
  have hB : B = e.conjAlgEquiv ℝ A := (LieAlgebra.conj_ad_apply φ x).symm
  have hrange : B.range = A.range.map e.toLinearMap := by
    rw [hB, LinearEquiv.conjAlgEquiv_apply, ← LinearMap.comp_assoc,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective),
      LinearMap.range_comp]
  have hr : finrank ℝ B.range = finrank ℝ A.range :=
    hrange ▸ (Submodule.equivMapOfInjective e.toLinearMap e.injective A.range).symm.finrank_eq
  have hn : IsNilpotent B ↔ IsNilpotent A := hB ▸
    IsNilpotent.map_iff (e.conjAlgEquiv ℝ).injective
  change IsNilpotent B ∧ finrank ℝ B.range ≤ r ↔
    IsNilpotent A ∧ finrank ℝ A.range ≤ r
  rw [hr, hn]

/-- Locally the nilpotent rank bound at the base point cuts out the derived
normal zero section in exponential slice coordinates. -/
theorem eventually_realNilpotentSlice_mem_rankSet_iff [LieAlgebra.IsKilling ℝ S]
    (b : Fin d → L) (D : NilpotentNormalEulerData (xᴰ x))
    (hx : IsNilpotent (LieAlgebra.ad ℝ L x)) :
    ∀ᶠ p : ((O × Z) × D.normal) in 𝓝 0,
      realNilpotentSlice b x D.normal p ∈
        adjointNilpotentRankSet (finrank ℝ (LieAlgebra.ad ℝ L x).range) ↔ p.2 = 0 := by
  let : IsTopologicalAddGroup (S) := inferInstanceAs (IsTopologicalAddGroup S₀)
  let : ContinuousSMul ℝ (S) := inferInstanceAs (ContinuousSMul ℝ S₀)
  have hV := eventually_eq_zero_of_nilpotent_of_adjointRank_le D
  have hs : Tendsto (Prod.snd : ((O × Z) × D.normal) → D.normal) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  refine (hs.eventually hV).mono ?_
  intro p hp
  let a := adjointParameterProduct b p.1.1
  let e := realAdjointParameterEquiv b p.1.1
  have he : (e : L →L[ℝ] L) = a := coe_realAdjointParameterEquiv b p.1.1
  let φ : L ≃ₗ⁅ℝ⁆ L :=
    { e.toLinearEquiv with
      map_lie' := fun {u v} ↦ by
        change (e : L →L[ℝ] L) ⁅u, v⁆ = ⁅(e : L →L[ℝ] L) u, (e : L →L[ℝ] L) v⁆
        rw [he, adjointParameterProduct_map_lie] }
  let v : L := realNilpotentSliceInclusion D.normal (p.1.2, p.2)
  have hφ : realNilpotentSlice b x D.normal p = φ (x + v) := by
    change a (x + v) = (e : L →L[ℝ] L) (x + v)
    rw [he]
  rw [hφ, mem_rankSet_lieEquiv_iff]
  change (IsNilpotent (LieAlgebra.ad ℝ L (x + v)) ∧
    finrank ℝ (LieAlgebra.ad ℝ L (x + v)).range ≤ finrank ℝ (LieAlgebra.ad ℝ L x).range) ↔ p.2 = 0
  rw [isNilpotent_ad_iff_derivedPart, finrank_range_ad_eq_derivedPart (x + v),
    finrank_range_ad_eq_derivedPart x, map_add,
    show (xᴰ v) = (p.2 : S) from derivedPart_centerAdjoinedNormalEquiv D.normal p.1.2 p.2]
  constructor
  · intro hm
    exact hp hm.1 hm.2
  · intro h
    rw [h, Submodule.coe_zero, add_zero]
    exact ⟨(isNilpotent_ad_iff_derivedPart x).mp hx, le_rfl⟩

/-- The exponential nilpotent slice gives a smooth local chart with central
parameters through the chosen point. -/
theorem exists_realNilpotentSlice_chart (D : NilpotentNormalEulerData (xᴰ x))
    {A : Set L} (hA : IsOpen A) (hxA : x ∈ A) :
    ∃ (d : ℕ) (b : Fin d → L) (e : OpenPartialHomeomorph (((Fin d → ℝ) × Z) × D.normal) L)
      (_J : (((Fin d → ℝ) × Z) × D.normal) ≃L[ℝ] L),
      0 ∈ e.source ∧ e.target ⊆ A ∧ EqOn e (realNilpotentSlice b x D.normal) e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl (LieAlgebra.ad ℝ L x).ker
  let bP := Module.finBasis ℝ P
  let m := finrank ℝ P
  let Q := Fin m → ℝ
  let b (i : Fin m) : L := (bP i : L)
  let W := D.normal
  let j := realNilpotentSliceInclusion W
  let M := adjointNormalTransverseEquiv hP (isCompl_range_ad_centerAdjoinedNormal x D.isCompl_normal)
  let N := bP.equivFun.symm.trans (LinearEquiv.neg ℝ)
  let J := ((N.prodCongr (centerAdjoinedNormalEquiv W)).trans M).toContinuousLinearEquiv
  have hJ (u : Q × (Z × W)) : J u = j u.2 + ⁅∑ i, u.1 i • b i, x + j 0⁆ := by
    change M (N u.1, centerAdjoinedNormalEquiv W u.2) = _
    rw [adjointNormalTransverseEquiv_apply, adjointNormalTransverseMap_apply, map_zero, add_zero]
    have hN : (N u.1 : L) = -(∑ i, u.1 i • b i) := by
      change ((-bP.equivFun.symm u.1 : P) : L) = _
      rw [Submodule.coe_neg, Basis.equivFun_symm_apply, Submodule.coe_sum]
      rfl
    rw [hN, lie_neg, lie_skew, add_comm]
    rfl
  obtain ⟨e, he0, heA, heq, he, hi⟩ := exists_realAdjointAffineSlice_chart b x j 0 J hA
    (by simpa using hxA) hJ
  let E := ContinuousLinearEquiv.prodAssoc ℝ Q Z W
  let e' := E.toHomeomorph.toOpenPartialHomeomorph.trans e
  refine ⟨m, b, e', E.trans J, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : (Q × Z) × W) ∈ univ ∧ E 0 ∈ e.source
    exact ⟨mem_univ _, by rw [map_zero]; exact he0⟩
  · exact inter_subset_left.trans heA
  · intro p hp
    exact heq hp.2
  · exact he.comp E.contDiff.contDiffOn fun _ hp ↦ hp.2
  · exact E.symm.contDiff.comp_contDiffOn (hi.mono inter_subset_left)

end Langlands.Archimedean
