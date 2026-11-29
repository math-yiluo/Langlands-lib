import Langlands.Covering.KazhdanPatterson.RealSLSpinCover
import Langlands.Covering.KazhdanPatterson.RealCorootSigns
import Langlands.Covering.KazhdanPatterson.SteinbergDefectTransport
import Langlands.Covering.KazhdanPatterson.SteinbergPowerRelations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The real quadratic Hilbert symbol in the special-linear spin cover -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open KTheory (realQuadraticHilbertSymbol realQuadraticNegOne)
open Langlands.QuadraticForm (CliffordSpinLift)
open Matrix (SpecialLinearGroup specialOrthogonalGroup)
open Matrix.SpecialLinearGroup (toGL)
open GeneralLinear.Iwasawa (diagonalUnits_val)

variable {m : ℕ}

/-- The signs of a diagonal half-turn in the two indicated directions. -/
noncomputable def planeSigns (i j : Fin m) (k : Fin m) : ℝ :=
  if k = i then -1 else if k = j then -1 else 1

private theorem planeSigns_sq (i j k : Fin m) : planeSigns i j k * planeSigns i j k = 1 := by
  unfold planeSigns
  split_ifs <;> norm_num

/-- Every lift of a coordinate-plane half-turn has square the nonidentity sign. -/
theorem realSLSpin_sq_of_planeSign (x : RealSLSpin m) {i j : Fin m} (hij : i ≠ j)
    (hx : (realSLSpinProjection m x).val = Matrix.diagonal (planeSigns i j)) :
    x ^ 2 = realSLSpinScalar m realQuadraticNegOne := by
  let g := realSLSpinProjection m x
  have horth : g.val.transpose * g.val = 1 := by
    rw [show g.val = _ from hx, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    exact funext (planeSigns_sq i j)
  let k : specialOrthogonalGroup (Fin m) ℝ := ⟨g.val, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr horth, g.property⟩⟩
  have hg : realSOInclusion m k = g := Subtype.ext rfl
  let s : RealCliffordSpin m := x.val.1
  have hsk : realCliffordSpinProjection m s = k := by
    calc
      _ = (realSLRetraction m).retract g := x.property
      _ = k := by rw [← hg, (realSLRetraction m).retract_inclusion]
  have he : realSLSpinInclude m s = x := by
    apply Subtype.ext
    exact Prod.ext rfl ((congrArg (realSOInclusion m) hsk).trans hg)
  let e := CliffordSpinLift.vectorAction (realSpinForm m) s
  have eh : LinearMap.toMatrix' e.toLinearMap = Matrix.diagonal (planeSigns i j) := by
    rw [← realCliffordSpinProjection_val, hsk]
    exact hx
  have hvec (v : Fin m → ℝ) (t : Fin m) : e v t = planeSigns i j t * v t := by
    have heq := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => A.mulVec v t) eh
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', Matrix.mulVec_diagonal] at heq
    exact heq
  have h₂ (v : Fin m → ℝ) : e (e v) = v := by
    funext t
    rw [hvec, hvec, ← mul_assoc, planeSigns_sq, one_mul]
  have hne : ∃ v, e v ≠ v := by
    refine ⟨Pi.single i 1, fun h => ?_⟩
    have ht := congrFun h i
    rw [hvec, Pi.single_eq_same, planeSigns, ite_eq_left rfl, mul_one] at ht
    norm_num at ht
  have hrank : Module.finrank ℝ (LinearMap.range (e.toLinearMap - LinearMap.id)) ≤ 2 := by
    have hle : LinearMap.range (e.toLinearMap - LinearMap.id) ≤ Pi.spanSubset ℝ ({i, j} : Set (Fin m)) := by
      rintro w ⟨v, rfl⟩
      apply Pi.mem_spanSubset_iff.mpr
      intro t ht
      have hi : t ≠ i := fun h => ht (by simp [h])
      have hj : t ≠ j := fun h => ht (by simp [h])
      change e v t - v t = 0
      rw [hvec, planeSigns, ite_eq_right hi, ite_eq_right hj, one_mul, sub_self]
    apply (Submodule.finrank_mono hle).trans
    rw [Pi.dim_spanSubset, Set.ncard_pair hij]
  rw [← he, ← map_pow, realCliffordSpin_sq_eq_scalar_of_plane_involution m s h₂ hne hrank]
  rfl

variable (r : ℕ)

local notation "q" => (realSLSpinProjection (r + 1))
local notation "hq" => (realSLSpinProjection_surjective (r + 1))
local notation "hc" => (realSLSpinKernel_central (r + 1))
local notation "hk" => (realSLSpinKernel_sq (r + 1))
local notation "ι₂" => (realSLSpinScalar (r + 1))

private theorem two_ne_zero_real : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num

local notation "L" => (powerMonomialLiftData 2 hq two_ne_zero_real)

private theorem simpleCoroot_negOne_square (i : Fin r) :
    (L).simpleCoroot i (-1) ^ 2 = ι₂ realQuadraticNegOne := by
  apply realSLSpin_sq_of_planeSign _ (Fin.castSucc_lt_succ (i := i)).ne
  rw [← rootCorootPowerLift_simple 2 two_ne_zero_real hq i (-1)]
  have ht := toGL_rootCorootPowerLift 2 hq two_ne_zero_real hc hk (Fin.castSucc_lt_succ (i := i)).ne (-1 : ℝˣ)
  have hv := congrArg (fun g : GeneralLinear (r + 1) ℝ => g.val) ht
  change (q (rootCorootPowerLift 2 hq (Fin.castSucc_lt_succ (i := i)).ne (-1))).val = _ at hv
  rw [hv, diagonalUnits_val]
  congr 1
  funext j
  by_cases h₁ : j = i.castSucc <;> by_cases h₂ : j = i.succ <;> simp [planeSigns, h₁, h₂]

private theorem realSLSpinScalar_central (a : rootsOfUnity 2 ℝ) : ι₂ a ∈ Subgroup.center (RealSLSpin (r + 1)) :=
  (hc) ((realSLSpinKernelEquiv (r + 1) a).property)

/-- The Steinberg projection lifts to the real special-linear spin cover. -/
noncomputable def realSpinSteinbergHom : TypeASteinbergGroup r ℝ →* RealSLSpin (r + 1) :=
  typeASteinbergCoverHom 2 hq two_ne_zero_real hc hk

theorem realSpinSteinbergHom_projection : (q).comp (realSpinSteinbergHom r) = typeASteinbergProjection r ℝ :=
  typeASteinbergCoverHom_projection 2 hq two_ne_zero_real hc hk

/-- Each Steinberg torus defect in the actual real spin cover is the quadratic Hilbert symbol. -/
theorem realSpinSteinbergHom_defect (α : TypeARoot (r + 1)) (a b : ℝˣ) :
    realSpinSteinbergHom r (typeASteinbergDefect α a b).val = ι₂ (realQuadraticHilbertSymbol a b) := by
  rw [typeASteinberg_map_defect_eq_rootCoroot 2 hq two_ne_zero_real hc hk (realSpinSteinbergHom r)
    (realSpinSteinbergHom_projection r)]
  by_cases hr : 0 < r
  · let i : Fin r := ⟨0, hr⟩
    have hij := (Fin.castSucc_lt_succ (i := i)).ne
    apply rootCorootPowerDefect_eq_of_bilinear 2 hq two_ne_zero_real hc hk ι₂
      (realSLSpinScalar_central r) realQuadraticHilbertSymbol hij
    intro x y
    change rootCorootPowerLift 2 hq hij x * rootCorootPowerLift 2 hq hij y *
      (rootCorootPowerLift 2 hq hij (x * y))⁻¹ = ι₂ (realQuadraticHilbertSymbol x y)
    exact realPowerCorootDefect_eq_hilbert hq hc hk (realSLSpinProjection_isCoveringMap (r + 1))
      ι₂ i (simpleCoroot_negOne_square r i) x y
  · have hzero : r = 0 := Nat.eq_zero_of_not_pos hr
    subst r
    let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact (α.property (Subsingleton.elim _ _)).elim

/-- The map on the Steinberg kernel, expressed in the scalar coefficients of the spin cover. -/
noncomputable def realSpinSteinbergCoefficient : (typeASteinbergProjection r ℝ).ker →* rootsOfUnity 2 ℝ :=
  (realSLSpinKernelEquiv (r + 1)).symm.toMonoidHom.comp
    (((realSpinSteinbergHom r).comp (typeASteinbergProjection r ℝ).ker.subtype).codRestrict (q).ker fun k => by
      change (q).comp (realSpinSteinbergHom r) k.val = 1
      rw [realSpinSteinbergHom_projection]
      exact k.property)

theorem realSpinSteinbergCoefficient_defect (α : TypeARoot (r + 1)) (a b : ℝˣ) :
    realSpinSteinbergCoefficient r (typeASteinbergDefect α a b) = realQuadraticHilbertSymbol a b := by
  apply (realSLSpinKernelEquiv (r + 1)).injective
  apply Subtype.ext
  have h := realSpinSteinbergHom_defect r α a b
  change ((realSLSpinKernelEquiv (r + 1)) ((realSLSpinKernelEquiv (r + 1)).symm _)).val = _
  rw [MulEquiv.apply_symm_apply]
  exact h

end Langlands.KazhdanPatterson
