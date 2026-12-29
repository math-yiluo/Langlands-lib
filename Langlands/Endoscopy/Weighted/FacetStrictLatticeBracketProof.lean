import Langlands.Endoscopy.Weighted.FacetGradeKernelLieInputs
import Langlands.Endoscopy.Weighted.FacetFixesRationalProof
import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof
import Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersProof

/-! # Strict depth increase under Lie brackets -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie RationalLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

attribute [local instance] affineBaseChange relationsFinite rootsFinite

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

namespace Chart

variable (C : Chart R P)

theorem lie_expand_toral_toral (T U : ToralPoint D K) :
    ⁅C.expand (T, 0), C.expand (U, 0)⁆ = 0 := by
  obtain ⟨ξ, -, hξ⟩ := C.toral T
  obtain ⟨ζ, -, hζ⟩ := C.toral U
  rw [hξ, hζ, ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie,
    IdentifiedCentralizersProof.toralVector_lie_toralVector, map_zero, map_zero]

theorem lie_expand_toral_root (T : ToralPoint D K) (a : R) :
    ⁅C.expand (T, 0), C.root a⁆ = T (D.datum.root a) • C.root a := by
  obtain ⟨ξ, hξ, h⟩ := C.toral T
  rw [h, root, ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie,
    PinnedOrbit.toral_bracket ξ (C.mem a), ← hξ, LeviCoordinates.coordinates_apply,
    map_smul, map_smul]

theorem expand_parts (X : Additive (lieKernel C.G K)) :
    X = C.expand ((C.expand.symm X).1, 0) + ∑ a, (C.expand.symm X).2 a • C.root a := by
  have e : C.expand (0, (C.expand.symm X).2) =
      ∑ a, (C.expand.symm X).2 a • C.root a := C.roots _
  rw [← e, ← map_add]
  simp

private theorem lie_root_root_zero (a b : R)
    (hopp : D.datum.root b ≠ -D.datum.root a)
    (hsum : ¬ ∃ d : R, D.datum.root d = D.datum.root a + D.datum.root b) :
    ⁅C.root a, C.root b⁆ = 0 := by
  let p := C.p.toSplitPinning
  let χ := C.L.weight (D.datum.root a + D.datum.root b)
  have hχ : χ ≠ 0 := by
    intro h
    have he := C.L.weight.injective (h.trans (map_zero C.L.weight).symm)
    exact hopp (eq_neg_of_add_eq_zero_right he)
  have hz : weightSpace p.inclusion χ = ⊥ := by
    by_contra h
    have hmem : χ ∈ Set.range p.rootDatum.root := by
      rw [p.isRootDatum.2.1]
      exact ⟨hχ, h⟩
    obtain ⟨j, hj⟩ := hmem
    exact hsum ⟨C.L.index j, C.L.weight.injective ((C.L.root j).trans hj)⟩
  have hw : ⁅C.raw a, C.raw b⁆ ∈ weightSpace p.inclusion χ := by
    unfold χ
    rw [map_add]
    exact Lie.lie_mem_weightSpace_add p.inclusion (C.mem a) (C.mem b)
  rw [hz, Submodule.mem_bot] at hw
  rw [root, root, ← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie,
    hw, map_zero, map_zero]

open FixesRational

variable {C} {w : Words W} {N : ℕ} {S : SplitChart R k}

private theorem splitBound_lie_root_root (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w) (hS : S.NormalizedBy w)
    (v : ToralPoint D ℚ) (a b : R) :
    C.splitBound v (v (D.datum.root a) + v (D.datum.root b)) ⁅C.root a, C.root b⁆ := by
  by_cases hopp : D.datum.root b = -D.datum.root a
  · obtain ⟨n, -, -, he, -⟩ := exists_bracket_normalized_opposite hp hn hC hS hopp
    rw [he, hopp, map_neg, add_neg_cancel, ← Int.cast_smul_eq_zsmul K]
    refine splitBound_smul C v (d := 0) _ (by simpa using
      (addValuation_intCast_nonneg (F := F) n)) ?_
    rw [splitBound, LinearEquiv.symm_apply_apply]
    refine ⟨fun χ => ?_, fun j => by simp⟩
    rw [toralCoroot_apply]
    simpa using addValuation_intCast_nonneg (F := F) (D.datum.toLinearMap χ (D.datum.coroot a))
  by_cases hsum : ∃ d : R, D.datum.root d = D.datum.root a + D.datum.root b
  · obtain ⟨d, hd⟩ := hsum
    obtain ⟨n, he, -⟩ := exists_bracket_normalized hp hn hC hS hd
    rw [he, ← Int.cast_smul_eq_zsmul K, C.splitBound_smul_root_iff, rootDepth, hd, map_add,
      sub_self]
    simpa using addValuation_intCast_nonneg (F := F) n
  rw [C.lie_root_root_zero a b hopp hsum]
  exact splitBound_zero C v _

private theorem splitBound_lie_toral (C : Chart R P) (v : ToralPoint D ℚ)
    {d s : ℚ} {T : ToralPoint D K} {b : R} {z : K}
    (hT : ∀ χ, ((d : ℝ) : WithTop ℝ) ≤ ord (T χ))
    (hz : ((rootDepth v s b : ℝ) : WithTop ℝ) ≤ ord z) :
    C.splitBound v (d + s) ⁅C.expand (T, 0), z • C.root b⁆ := by
  rw [lie_smul, C.lie_expand_toral_root]
  refine splitBound_smul C v (d := d + v (D.datum.root b)) _ ?_
    (splitBound_smul C v (d := v (D.datum.root b)) _ ?_
      ((C.splitBound_root_iff v _ b).mpr le_rfl))
  · rw [add_sub_add_left_eq_sub]
    exact hz
  · rw [add_sub_cancel_right]
    exact hT _

private theorem splitBound_lie_lines (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w) (hS : S.NormalizedBy w)
    (v : ToralPoint D ℚ) {d s : ℚ} (a b : R) {y z : K}
    (hy : ((rootDepth v d a : ℝ) : WithTop ℝ) ≤ ord y)
    (hz : ((rootDepth v s b : ℝ) : WithTop ℝ) ≤ ord z) :
    C.splitBound v (d + s) ⁅y • C.root a, z • C.root b⁆ := by
  rw [smul_lie, lie_smul]
  refine splitBound_smul C v (d := v (D.datum.root a) + s) _ ?_
    (splitBound_smul C v (d := v (D.datum.root a) + v (D.datum.root b)) _ ?_
      (splitBound_lie_root_root hp hn hC hS v a b))
  · rw [add_sub_add_right_eq_sub]
    exact hy
  · rw [add_sub_add_left_eq_sub]
    exact hz

/-- The geometric Lie filtration is compatible with addition of depths. -/
theorem splitBound_lie (hp : WaldspurgerGood N (ringChar k))
    (hn : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w) (v : ToralPoint D ℚ)
    {d s : ℚ} {Y X : Additive (lieKernel C.G K)}
    (hY : C.splitBound v d Y) (hX : C.splitBound v s X) :
    C.splitBound v (d + s) ⁅Y, X⁆ := by
  obtain ⟨S, hS, -, -⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem
    splitChartRank hp hn hC
  rw [C.expand_parts Y, C.expand_parts X, add_lie, lie_add, lie_add,
    C.lie_expand_toral_toral, zero_add, lie_sum, sum_lie, sum_lie]
  refine FixesRational.splitBound_add C v (splitBound_sum C v _ fun b _ => ?_)
    (FixesRational.splitBound_add C v (splitBound_sum C v _ fun a _ => ?_)
      (splitBound_sum C v _ fun a _ => ?_))
  · exact splitBound_lie_toral C v hY.1 (hX.2 b)
  · rw [← lie_skew, ← neg_one_smul K, add_comm d s]
    refine splitBound_smul C v (d := s + d) _ ?_ (splitBound_lie_toral C v hX.1 (hY.2 a))
    simp
  · rw [lie_sum]
    exact splitBound_sum C v _ fun b _ => splitBound_lie_lines hp hn hC hS v a b
      (hY.2 a) (hX.2 b)

end Chart

/-- Bracketing with a strict depth-zero vector raises depth strictly. -/
theorem strictLatticeBracket : StrictLatticeBracketStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hn hC _ _ f d Y X hY hX
  obtain ⟨δ, hδ, h⟩ := f.exists_lattice_of_mem_strict hY
  rw [zero_add] at h
  apply f.lattice_add_le_strict hδ
  rw [← f.splitBound_iff, add_comm d δ]
  change C.splitBound v (δ + d) (lieKernelMapLinear C.G (Algebra.ofId F (SeparableClosure F)) ⁅Y, X⁆)
  rw [Lie.lieKernelMapLinear_lie]
  exact Chart.splitBound_lie hp hn hC v ((f.splitBound_iff _ _ _).mpr h)
    ((f.splitBound_iff _ _ _).mpr hX)

end Langlands.Endoscopy.Weighted.Facet
