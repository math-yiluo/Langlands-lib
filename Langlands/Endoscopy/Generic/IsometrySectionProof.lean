import Langlands.Endoscopy.Generic.IsometrySection
import Langlands.Endoscopy.Generic.LongStringSectionProof
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed

/-! # Correcting an intertwiner by a local square root -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Filter HarmonicAnalysis
namespace IsometrySection

private theorem square_chart {F A : Type} [NontriviallyNormedField F] [CharZero F]
    [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] :
    ∃ e : OpenPartialHomeomorph A A, 1 ∈ e.source ∧ ∀ x, e x = x * x := by
  let l : A ≃L[F] A :=
    { LinearEquiv.smulOfUnit (M := A) (Units.mk0 (2 : F) two_ne_zero) with
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have hh : HasStrictFDerivAt (fun x : A => x * x) (l : A →L[F] A) 1 := by
    have h := hasStrictFDerivAt_id (𝕜 := F) (1 : A)
    convert h.mul' h using 1
    · rfl
    ext x
    change (2 : F) • x = _
    simp [two_smul]
  exact ⟨hh.toOpenPartialHomeomorph _, hh.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

variable {F ι : Type} [NontriviallyNormedField F] [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι F

private theorem self_adjoint (σ : M → M) (hm : ∀ u v, σ (u*v) = σ v * σ u)
    (hi : ∀ u, σ (σ u) = u) (Q : Mˣ) (P D : M) (h : Q.val * D = σ P * Q.val * P)
    (hs : σ Q.val = Q.val ∨ σ Q.val = -Q.val) : σ D * Q.val = Q.val * D := by
  have e := congrArg σ h
  simp only [hm, hi, ← mul_assoc] at e
  rw [h]
  rcases hs with hs|hs
  · rwa [hs] at e
  · simpa only [hs, Matrix.mul_neg, Matrix.neg_mul, neg_inj] using e

private theorem commutes (σ : M → M) (hm : ∀ u v, σ (u*v) = σ v * σ u)
    (Q : Mˣ) (P D X Y : M) (h : Q.val * D = σ P * Q.val * P)
    (hx : σ X * Q.val = -(Q.val * X)) (hy : σ Y * Q.val = -(Q.val * Y))
    (hp : X * P = P * Y) : D * Y = Y * D := by
  have ht := congrArg σ hp
  rw [hm, hm] at ht
  apply Q.mul_right_inj.mp
  rw [← mul_assoc, h, ← mul_assoc Q.val Y, ← neg_eq_iff_eq_neg.mpr hy,
    neg_mul, mul_assoc (σ Y), h, ← mul_assoc, ← mul_assoc (σ Y), ← ht, mul_assoc (σ P) (σ X), hx]
  simp only [mul_assoc, neg_mul, mul_neg, neg_neg, hp]

private theorem correction (σ : M → M) (hm : ∀ u v, σ (u*v) = σ v * σ u)
    (h1 : σ 1 = 1) (Q W : Mˣ) (P X Y : M) (h : Q.val * (W.val * W.val) = σ P * Q.val * P)
    (hs : σ W.val * Q.val = Q.val * W.val) (hc : W.val * Y = Y * W.val)
    (hp : X * P = P * Y) :
    let S := P * (W⁻¹).val
    σ S * Q.val * S = Q.val ∧ X * S = S * Y := by
  let S := P * (W⁻¹).val
  have e : S * W.val = P := by simp [S, mul_assoc]
  constructor
  · apply W.mul_left_inj.mp
    have hu : IsUnit (σ W.val) := by
      refine ⟨⟨_, σ (W⁻¹).val, ?_, ?_⟩, rfl⟩
      · rw [← hm, Units.inv_mul, h1]
      · rw [← hm, Units.mul_inv, h1]
    apply hu.mul_right_inj.mp
    change σ W.val * (σ S * Q.val * S * W.val) = _
    rw [← mul_assoc Q.val] at h
    rw [← hs] at h
    rw [← mul_assoc (σ W.val) Q.val, h, ← mul_assoc, ← mul_assoc, ← mul_assoc (σ W.val) (σ S),
      ← hm, e, mul_assoc, e]
  · apply W.mul_left_inj.mp
    change X * S * W.val = S * Y * W.val
    rw [mul_assoc, e, hp, mul_assoc, ← hc, ← mul_assoc, e]

private theorem root_relation {α : Type} {l : Filter α} {r s : α → M}
    (e : OpenPartialHomeomorph M M) (he : 1 ∈ e.source) (hsq : ∀ x, e x = x * x)
    (J : Mˣ) (hr : Tendsto r l (𝓝 1)) (hs : Tendsto s l (𝓝 1)) :
    ∀ᶠ t in l, s t * s t * J.val = J.val * (r t * r t) → s t * J.val = J.val * r t := by
  have hh : Tendsto (fun t => (J⁻¹).val * s t * J.val) l (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (J⁻¹).val)).mul hs).mul
      (tendsto_const_nhds (x := J.val))
  filter_upwards [hh.eventually (e.open_source.mem_nhds he),
    hr.eventually (e.open_source.mem_nhds he)] with t ht ht' h
  apply (J⁻¹).mul_right_inj.mp
  rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  apply e.injOn ht ht'
  rw [hsq, hsq]
  calc
    _ = (J⁻¹).val * (s t * s t * J.val) := by
      simp only [mul_assoc]
      rw [← mul_assoc J.val (J⁻¹).val, Units.mul_inv, one_mul]
    _ = _ := by rw [h, ← mul_assoc, Units.inv_mul, one_mul]

open scoped Matrix.Norms.Operator in
private theorem matrix_chart [CompleteSpace F] [CharZero F] :
    ∃ e : OpenPartialHomeomorph M M, 1 ∈ e.source ∧ ∀ x, e x = x * x := by
  exact @square_chart F M _ _ _ _ (inferInstanceAs (CompleteSpace (ι → ι → F)))

end IsometrySection
open IsometrySection

theorem isometrySection : IsometrySectionStatement := by
  intro F _ _ _ ι _ _ σ Q n Y hσ h1 hm hi hs hy hd hy0 hyn
  let M := Matrix ι ι F
  let : IsModuleTopology F M := isModuleTopology_matrix F _ _
  obtain ⟨P,hp,hpX⟩ := longStringSection n Y hd hy0 hyn
  obtain ⟨e,he,hsq⟩ := matrix_chart (ι := ι) (F := F)
  have tr {r : M → M} (hr : Tendsto r (𝓝 Y) (𝓝 1)) :
      Tendsto (fun X => σ (r X)) (𝓝 Y) (𝓝 (1 : M)) := by
    simpa only [h1] using! (hσ.tendsto 1).comp hr
  let D : M → M := fun X => (Q⁻¹).val * σ (P X) * Q.val * P X
  have hd : Tendsto D (𝓝 Y) (𝓝 (e 1)) := by
    simpa only [hsq, h1, mul_one, Units.inv_mul] using!
      (((tendsto_const_nhds (x := (Q⁻¹).val)).mul (tr hp)).mul
        (tendsto_const_nhds (x := Q.val))).mul hp
  obtain ⟨W,hw,hw'⟩ := BaseChange.finiteAlgebra_exists_tendsto_unit (F := F) (a := (1 : Mˣ))
    ((e.tendsto_symm he).comp hd)
  have w : Tendsto (fun X => (W X).val) (𝓝 Y) (𝓝 (1 : M)) :=
    (Units.continuous_val.tendsto 1).comp hw
  have wt : Tendsto (fun X => σ (W X).val) (𝓝 Y) (𝓝 (1 : M)) := tr w
  have hP : Tendsto (fun X => P X * ((W X)⁻¹).val) (𝓝 Y) (𝓝 (1 : M)) := by
    have wi := (Units.continuous_val.tendsto _).comp hw.inv
    simpa only [inv_one, Units.val_one, one_mul] using! hp.mul wi
  obtain ⟨a,ha,ha'⟩ := BaseChange.finiteAlgebra_exists_tendsto_unit (F := F) (a := (1 : Mˣ)) hP
  have hn : IsNilpotent Y := ⟨n+1, hy0⟩
  obtain ⟨J,hJ⟩ := hn.isUnit_add_one
  refine ⟨a,ha,?_⟩
  filter_upwards [hpX, ha', hw', hd.eventually (e.open_target.mem_nhds (e.map_source he)),
    root_relation e he hsq Q w wt, root_relation e he hsq J w w]
    with X hPX hA hW hD ht hc hx hxQ
  have hh : Q.val * ((W X).val * (W X).val) = σ (P X) * Q.val * P X := by
    rw [← hsq, hW, Function.comp_apply, e.right_inv hD]
    simp only [D, ← mul_assoc, Units.mul_inv, one_mul]
  have hself := self_adjoint σ hm hi Q _ _ hh hs
  rw [hm] at hself
  have hcomm := commutes σ hm Q _ _ _ _ hh (eq_neg_of_add_eq_zero_left hxQ)
    (eq_neg_of_add_eq_zero_left hy) (hPX hx)
  have hcomm' := hc (by rw [hJ, mul_add, add_mul, hcomm, one_mul, mul_one])
  rw [hJ, mul_add, add_mul, one_mul, mul_one, add_left_inj] at hcomm'
  rw [hA]
  exact correction σ hm h1 Q _ _ _ _ hh (ht hself) hcomm' (hPX hx)

end Langlands.Endoscopy.Generic
