import Langlands.Endoscopy.LieTrace.Sl2Character
import Langlands.Endoscopy.LieTrace.IntegralSl2WeightsProof
import Langlands.GroupScheme.Lie.LeftInvariantDerivations
import Langlands.GroupScheme.AffineLinearEmbedding.Comodule
import Mathlib.Algebra.DirectSum.Decomposition

/-! # Scaling the weight spaces of the coordinate algebra -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open GroupScheme GroupScheme.Lie Module Coalgebra WithConv
universe u v

namespace Sl2Weights
variable {k : Type u} [Field k] [CharZero k] {B : Type v} [CommRing B] [Bialgebra k B]
local notation "D" => counitDerivationLie k B k
local notation "ε" => (counit (R := k) : B →ₗ[k] k)

private abbrev op (h : D) : End k B := (extendLeftInvariantLieHom h).toLinearMap

omit [CharZero k] in
private theorem op_lie (x y : D) : op ⁅x, y⁆ = op x * op y - op y * op x := by
  apply LinearMap.ext
  intro b
  change extendLeftInvariantLieHom ⁅x, y⁆ b = _
  rw [LieHom.map_lie, Derivation.commutator_apply]
  rfl

open GroupScheme.IntegralLinearEmbedding in
private theorem span_coordinates {h z f : D} (t : IsSl2Triple h z f) :
    (⨆ m : ℤ, (op h).eigenspace (m : k)) = ⊤ := by
  classical
  have hEB : op z * op f = op f * op z + op h := by
    apply eq_add_of_sub_eq'
    rw [← op_lie, t.lie_e_f]
  have hHE : op h * op z = op z * op h + (2 : k) • op z := by
    apply eq_add_of_sub_eq'
    rw [← op_lie, t.lie_h_e_smul k]
    unfold op
    rw [map_smul]
    rfl
  have hHB : op h * op f = op f * op h - (2 : k) • op f := by
    rw [sub_eq_add_neg]
    apply eq_add_of_sub_eq'
    rw [← op_lie, t.lie_lie_smul_f k]
    unfold op
    rw [map_neg, map_smul]
    rfl
  apply top_unique
  intro b _
  let S : Finset B := {b}
  let V := translateSpan (R := k) S
  have : FiniteDimensional k V := Module.Finite.of_fg (translateSpan_fg S)
  have hv (x : D) : ∀ w ∈ V, op x w ∈ V := fun _ hw => rightAct_mem_translateSpan S x.val.ofConv hw
  refine subspace_le_weights (hv h) ?_ (subset_translateSpan S (by simp [S] : b ∈ (S : Set B)))
  refine integralSl2Weights ((op z).restrict (hv z)) ((op f).restrict (hv f)) _ ?_ ?_ ?_
  · exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hEB x.val)
  · exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hHE x.val)
  · exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hHB x.val)

private theorem character_of_weights (H : Derivation k B B) (t : kˣ)
    (hspan : (⨆ m : ℤ, End.eigenspace H.toLinearMap (m : k)) = ⊤) :
    ∃ χ : B →ₐ[k] k, ∀ (m : ℤ) (x : B), H x = (m : k) • x → χ x = t.val ^ m * ε x := by
  let W (m : ℤ) := End.eigenspace H.toLinearMap (m : k)
  have hi : DirectSum.IsInternal W := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((End.eigenspaces_iSupIndep H.toLinearMap).comp (Int.cast_injective (α := k))) hspan
  let := hi.chooseDecomposition
  let ξ (m : ℤ) : W m →ₗ[k] k := t.val ^ m • ((ε).comp (W m).subtype)
  let a := (DirectSum.toModule k ℤ k ξ).comp (DirectSum.decomposeLinearEquiv W).toLinearMap
  have ha (m : ℤ) (x : B) (hx : H x = (m : k) • x) : a x = t.val ^ m * ε x := by
    have hw : x ∈ W m := End.mem_eigenspace_iff.mpr hx
    simp only [a, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply]
    rw [DirectSum.decompose_of_mem W hw, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    rfl
  have hone : a 1 = 1 := by
    rw [ha 0 1 (by simp), zpow_zero, one_mul]
    exact map_one (Bialgebra.counitAlgHom k B)
  have hmul (x y : B) : a (x * y) = a x * a y := by
    have hall (b : B) : b ∈ ⨆ m, W m := by rw [show (⨆ m, W m) = ⊤ from hspan]; trivial
    refine Submodule.iSup_induction W (motive := fun v => a (v * y) = a v * a y)
      (hall x) ?_ (by simp) (fun u v hu hv => by rw [add_mul, map_add, map_add, hu, hv, add_mul])
    intro m u hu
    have hu' : H u = (m : k) • u := End.mem_eigenspace_iff.mp hu
    refine Submodule.iSup_induction W (motive := fun v => a (u * v) = a u * a v)
      (hall y) ?_ (by simp) (fun v w hv hw => by rw [mul_add, map_add, map_add, hv, hw, mul_add])
    intro n v hv
    have hv' : H v = (n : k) • v := End.mem_eigenspace_iff.mp hv
    have huv : H (u * v) = ((m+n : ℤ) : k) • (u * v) := by
      rw [H.leibniz, hu', hv', smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm,
        mul_comm v u, Int.cast_add, add_smul, add_comm]
    rw [ha (m+n) _ huv, ha m _ hu', ha n _ hv', zpow_add₀ t.ne_zero,
      show ε (u * v) = ε u * ε v from map_mul (Bialgebra.counitAlgHom k B) u v]
    ring
  exact ⟨AlgHom.ofLinearMap a hone hmul, ha⟩

open GroupScheme.AffineLinearEmbedding
open scoped TensorProduct

omit [CharZero k] in
private theorem conv_apply (a b : WithConv (Module.Dual k B)) (v : B) :
    (a * b).ofConv v = a.ofConv (rightAct b.ofConv v) := by
  rw [LinearMap.convMul_def, rightAct_apply]
  change LinearMap.mul' k k (TensorProduct.map a.ofConv b.ofConv (comul v)) = _
  generalize (comul (R := k) v : B ⊗[k] B) = w
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [CharZero k] in
private theorem shift {h x : D} {m n : ℤ} (hx : ⁅h, x⁆ = (m : k) • x)
    {v : B} (hv : op h v = (n : k) • v) :
    op h (op x v) = ((n + m : ℤ) : k) • op x v := by
  have hbr : op h * op x = op x * op h + (m : k) • op x := by
    apply eq_add_of_sub_eq'
    rw [← op_lie, hx]
    unfold op
    rw [map_smul]
    rfl
  change (op h * op x) v = _
  rw [hbr, LinearMap.add_apply, End.mul_apply, hv, map_smul, LinearMap.smul_apply,
    Int.cast_add, add_smul]

omit [CharZero k] in
private theorem conv_eq {h x : D} {m : ℤ} (hx : ⁅h, x⁆ = (m : k) • x)
    (hs : (⨆ n : ℤ, (op h).eigenspace (n : k)) = ⊤)
    {χ : B →ₐ[k] k} {t : kˣ}
    (hχ : ∀ (n : ℤ) (v : B), op h v = (n : k) • v → χ v = t.val ^ n * ε v) :
    toConv χ.toLinearMap * x.val = (t.val ^ m) • (x.val * toConv χ.toLinearMap) := by
  apply ofConv_injective
  apply LinearMap.ext
  intro b
  have hb : b ∈ ⨆ n : ℤ, (op h).eigenspace (n : k) := by rw [hs]; trivial
  refine Submodule.iSup_induction _ (motive := fun v =>
    (toConv χ.toLinearMap * x.val).ofConv v =
      ((t.val ^ m) • (x.val * toConv χ.toLinearMap)).ofConv v)
    hb ?_ (by simp) (fun u v hu hv => by rw [map_add, map_add, hu, hv])
  intro n v hv
  have hv' : op h v = (n : k) • v := End.mem_eigenspace_iff.mp hv
  have hl : op h (leftAct x.val.ofConv v) = (n : k) • leftAct x.val.ofConv v := by
    change rightAct h.val.ofConv _ = _
    rw [rightAct_leftAct]
    change leftAct x.val.ofConv (op h v) = _
    rw [hv', map_smul]
  have hr : ε (op x v) = x.val.ofConv v :=
    LinearMap.congr_fun (counit_comp_extendLeftInvariant x) v
  rw [ofConv_smul, LinearMap.smul_apply, conv_apply, conv_apply,
    ← apply_leftAct (toConv χ.toLinearMap).ofConv x.val.ofConv]
  change χ (op x v) = t.val ^ m * χ (leftAct x.val.ofConv v)
  rw [hχ _ _ (shift hx hv'), hχ _ _ hl, hr, apply_leftAct, rightAct_counit, zpow_add₀ t.ne_zero]
  ring

end Sl2Weights

open Sl2Weights in
theorem sl2Character : Sl2CharacterStatement.{u,v} := by
  intro k _ _ B _ _ h z f htr t
  have hs := span_coordinates htr
  obtain ⟨χ, hχ⟩ := character_of_weights (extendLeftInvariantLieHom h) t hs
  exact ⟨χ, fun _ _ hx => conv_eq hx hs hχ⟩

end Langlands.Endoscopy.LieTrace
