import Langlands.Endoscopy.LieTrace.IntegralSl2Weights
import Langlands.Algebra.JacobsonMorozov
import Langlands.Algebra.Sl2NormalWeights
import Langlands.LinearAlgebra.RaisingRangeTrace
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Tactic.LinearCombination

/-! # Weight automorphisms and the transverse weight sum -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation

open LieAlgebra Module Langlands.LinearAlgebra

universe u v
variable {F : Type u} [Field F] [CharZero F] {L : Type v} [LieRing L] [LieAlgebra F L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Integral weights of an inner derivation give a family of automorphisms.
The action on the zero weight fixes the centre pointwise. -/
theorem weight_automorphism {h : L}
    (hspan : (⨆ i : ℤ, (ad F L h).eigenspace (i : F)) = ⊤) {a : F} (ha : a ≠ 0) :
    ∃ g : L ≃ₗ⁅F⁆ L, (∀ c ∈ LieAlgebra.center F L, g c = c) ∧
      ∀ (i : ℤ) (x : L), ⁅h, x⁆ = (i : F) • x → g x = (a ^ i) • x := by
  let D : ℤ → Submodule F L := fun i => (ad F L h).eigenspace (i : F)
  have hi : iSupIndep D := (ad F L h).eigenspaces_iSupIndep.comp Int.cast_injective
  let : DirectSum.Decomposition D :=
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hspan).chooseDecomposition
  let f : F → End F L := fun b =>
    (DirectSum.toModule F ℤ L (fun i => (b ^ (i : ℤ)) • (D i).subtype)).comp
      (DirectSum.decomposeLinearEquiv D).toLinearMap
  have hf (b : F) (i : ℤ) (x : L) (hx : x ∈ D i) : f b x = b ^ i • x := by
    let y : D i := ⟨x, hx⟩
    change f b y.val = _
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
    rfl
  have inv (b c : F) (hbc : b * c = 1) (x : L) : f b (f c x) = x := by
    induction x using DirectSum.Decomposition.inductionOn D with
    | zero => simp
    | @homogeneous i x =>
      rw [hf c i x.val x.property, map_smul, hf b i x.val x.property, smul_smul,
        ← mul_zpow, mul_comm c b, hbc, one_zpow, one_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hlie (x y : L) : f a ⁅x, y⁆ = ⁅f a x, f a y⁆ := by
    induction x using DirectSum.Decomposition.inductionOn D with
    | zero => simp
    | add x z hx hz => rw [add_lie, map_add, map_add, add_lie, hx, hz]
    | @homogeneous i x =>
      induction y using DirectSum.Decomposition.inductionOn D with
      | zero => simp
      | add y z hy hz => rw [lie_add, map_add, map_add, lie_add, hy, hz]
      | @homogeneous j y =>
        have hx : ⁅h, x.val⁆ = (i : F) • x.val := Module.End.mem_eigenspace_iff.mp x.property
        have hy : ⁅h, y.val⁆ = (j : F) • y.val := Module.End.mem_eigenspace_iff.mp y.property
        have hxy : ⁅x.val, y.val⁆ ∈ D (i+j) := by
          apply Module.End.mem_eigenspace_iff.mpr
          change ⁅h, ⁅x.val, y.val⁆⁆ = _
          rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Int.cast_add, add_smul]
        rw [hf a _ _ hxy, hf a i _ x.property, hf a j _ y.property, smul_lie,
          lie_smul, smul_smul, zpow_add₀ ha]
  let g : L ≃ₗ⁅F⁆ L :=
    { toLinearMap := f a
      map_lie' := fun {x y} => hlie x y
      invFun := f a⁻¹
      left_inv := inv _ _ (inv_mul_cancel₀ ha)
      right_inv := inv _ _ (mul_inv_cancel₀ ha) }
  refine ⟨g, ?_, fun i x hx => hf a i x (Module.End.mem_eigenspace_iff.mpr hx)⟩
  intro c hc
  have hc' : c ∈ D 0 := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅h, c⁆ = ((0 : ℤ) : F) • c
    simpa using (LieModule.mem_maxTrivSubmodule F L L c).mp hc h
  change f a c = c
  rw [hf a 0 _ hc', zpow_zero, one_smul]

variable [FiniteDimensional F L]

theorem triple_weight_span (hint : LieTrace.IntegralSl2WeightsStatement.{u,v})
    {h e f : L} (ht : IsSl2Triple h e f) :
    (⨆ i : ℤ, (ad F L h).eigenspace (i : F)) = ⊤ := by
  apply hint (ad F L e) (ad F L f) (ad F L h)
  · apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, ht.lie_e_f]
  · apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, ht.lie_h_e_smul F, map_smul]
  · rw [sub_eq_add_neg]
    apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, ht.lie_lie_smul_f F, map_neg, map_smul]

omit [CharZero F] [FiniteDimensional F L] in
private theorem skew_ad (x y z : L) :
    killingForm F L (ad F L x y) z + killingForm F L y (ad F L x z) = 0 := by
  change LieModule.traceForm F L L ⁅x, y⁆ z + LieModule.traceForm F L L y ⁅x, z⁆ = 0
  rw [LieModule.traceForm_apply_lie_apply' F L L, neg_add_cancel]

/-- On a complement to the raising range, the sum of the negatives of the
Cartan weights equals the rank of the raising operator. -/
theorem transverse_weight_sum [IsKilling F L] {h e : L} (he : ⁅h,e⁆ = (2 : F) • e)
    {W : Submodule F L} (hc : IsCompl (ad F L e).range W)
    (b : Basis (Fin (finrank F W)) F W) (m : Fin (finrank F W) → ℕ)
    (hw : ∀ i, ⁅h, (b i : L)⁆ = (-(m i : F)) • (b i : L)) :
    ∑ i, m i = finrank F (ad F L e).range := by
  let A := ad F L e
  let H := ad F L h
  have hHA : H * A = A * H + (2 : F) • A := by
    apply eq_add_of_sub_eq'
    rw [← Ring.lie_def, ← LieHom.map_lie, he, map_smul]
  have hr : ∀ y ∈ A.range, H y ∈ A.range :=
    fun _ hy => Langlands.Algebra.sl2Cartan_raise_range_le_comap hHA hy
  let S : End F W := b.constr F fun i => (-(m i : F)) • b i
  have hS (i) : S (b i) = (-(m i : F)) • b i := by simp [S]
  have hco : W.subtype.comp S = H.comp W.subtype := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, hS, map_smul]
    exact (hw i).symm
  have hβ := IsKilling.killingForm_nondegenerate F L
  have htr := two_mul_trace_eq_of_bilinFormWeight hβ (T := H) (c := 0)
    (fun u v => by simpa only [zero_mul] using skew_ad (F := F) h u v)
  have htro := two_mul_trace_restrict_raise_range hβ (skew_ad e) (skew_ad h) hHA hr
  let p := A.range.prodEquivOfIsCompl W hc
  have hsplit : p.symm.conj H = LinearMap.prodMap (H.restrict hr) S := by
    apply LinearMap.ext
    intro z
    apply p.injective
    change p (p.symm (H (p z))) = p _
    rw [LinearEquiv.apply_symm_apply]
    change H ((z.1 : L) + (z.2 : L)) = H (z.1 : L) + (S z.2 : L)
    rw [map_add]
    exact congrArg (H (z.1 : L) + ·) (LinearMap.congr_fun hco.symm z.2)
  have hadd := LinearMap.trace_conj' H p.symm
  rw [hsplit, LinearMap.trace_prodMap'] at hadd
  have hs : LinearMap.trace F W S = -((∑ i, m i : ℕ) : F) := by
    rw [LinearMap.trace_eq_matrix_trace F b, Matrix.trace, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag, LinearMap.toMatrix_apply, hS]
  apply Nat.cast_injective (R := F)
  change ((∑ i, m i : ℕ) : F) = (finrank F A.range : F)
  rw [hs] at hadd
  linear_combination -hadd + htro / 2 - htr / 2

end Langlands.Endoscopy.LieKernel.CartanSaturation
