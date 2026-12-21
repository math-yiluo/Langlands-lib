import Langlands.Endoscopy.Tempered.SplitOrbitOpenStatement
import Langlands.Endoscopy.Classical.SplitBCParabolic
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
open scoped Topology _root_.Matrix
namespace Langlands.Endoscopy.SplitBC
open Filter MeasureTheory HarmonicAnalysis QuotientIntegration MulAction ActionOrbital
namespace CyclicOrbit

section Algebra
variable {d : ℕ} {F : Type} [Field F]
local notation "M" => Matrix (Fin d) (Fin d) F

private theorem nil_power {X : M} (h : IsNilpotent X) : X ^ d = 0 := by
  have hc := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  simpa only [hc, Fintype.card_fin, map_pow, Polynomial.aeval_X] using X.aeval_self_charpoly

private def frame (v : Fin d → F) (X : M) : M :=
  Matrix.of fun i j => ((X ^ j.val) *ᵥ v) i

private theorem cyclic {Y : M} (h : ∀ k : ℕ, Y ^ k = 0 ↔ d ≤ k) :
    ∃ v : Fin d → F, IsUnit (frame v Y) := by
  by_cases hd : d = 0
  · subst d
    exact ⟨0, (show frame 0 Y = 1 from Subsingleton.elim _ _) ▸ isUnit_one⟩
  have hh : Y ^ (d - 1) ≠ 0 := mt (h _).mp (by omega)
  obtain ⟨v,hv⟩ : ∃ v : Fin d → F, (Y ^ (d - 1)) *ᵥ v ≠ 0 := by
    by_contra! hz
    apply hh
    ext i j
    simpa using congrFun (hz (Pi.single j 1)) i
  refine ⟨v, Matrix.linearIndependent_col_iff_isUnit.mp ?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  change ∑ i : Fin d, c i • ((Y ^ i.val) *ᵥ v) = 0 at hc
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hh' := congrArg (fun z => (Y ^ (d - 1 - j.val)) *ᵥ z) hc
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
      Matrix.mulVec_zero] at hh'
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hh'
    · rw [show d - 1 - j.val + j.val = d - 1 by omega] at hh'
      exact (smul_eq_zero.mp hh').resolve_right hv
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hl|hl
      · rw [ih i hl, zero_smul]
      · rw [(h _).mpr (by omega), Matrix.zero_mulVec, smul_zero]

private theorem shift (v : Fin d → F) (X : M) (hx : X ^ d = 0) :
    X * frame v X = frame v X * Matrix.of (fun i j : Fin d =>
      if i.val = j.val + 1 then (1 : F) else 0) := by
  ext i j
  have hl : (X * frame v X) i j = ((X ^ (j.val + 1)) *ᵥ v) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl
  rw [hl, Matrix.mul_apply]
  by_cases hj : j.val + 1 < d
  · let k : Fin d := ⟨j.val + 1, hj⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [frame, k]
    · intro t _ ht
      simp [show t.val ≠ j.val + 1 from fun h => ht (Fin.ext h)]
  · have e : j.val + 1 = d := by omega
    simp [e, hx, fun t : Fin d => t.isLt.ne]

private theorem frame_map [TopologicalSpace F] [IsTopologicalRing F] {Y : M}
    (h : ∀ k : ℕ, Y ^ k = 0 ↔ d ≤ k) :
    ∃ P : M → M, Tendsto P (𝓝 Y) (𝓝 1) ∧ ∀ X, IsNilpotent X → X * P X = P X * Y := by
  obtain ⟨v, u, hu⟩ := cyclic h
  refine ⟨fun X => frame v X * (u⁻¹).val, ?_, ?_⟩
  · have cf : Continuous (frame v : M → M) := by
      apply continuous_matrix
      intro i j
      exact (continuous_apply i).comp ((continuous_id.pow j.val).matrix_mulVec
        (continuous_const (y := v)))
    simpa only [← hu, Units.mul_inv] using
      (cf.tendsto Y).mul (tendsto_const_nhds (x := (u⁻¹).val))
  · intro X hx
    have e := shift v Y ((h d).mpr le_rfl)
    rw [← hu] at e
    apply u.isUnit.mul_left_inj.mp
    rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one, mul_assoc, e, ← mul_assoc,
      mul_assoc (frame v X), Units.inv_mul, mul_one, shift v X (nil_power hx)]

end Algebra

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

section Root
variable {d : ℕ} {F : Type} [Field F]
local notation "M" => Matrix (Fin d) (Fin d) F

private theorem self_adjoint (Q : Mˣ) (P D : M) (h : Q.val * D = Pᵀ * Q.val * P)
    (hs : Q.valᵀ = Q.val ∨ Q.valᵀ = -Q.val) : Dᵀ * Q.val = Q.val * D := by
  have e := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← mul_assoc] at e
  rw [h]
  rcases hs with hs|hs
  · rwa [hs] at e
  · simpa only [hs, Matrix.mul_neg, Matrix.neg_mul, neg_inj] using e

private theorem commutes (Q : Mˣ) (P D X Y : M) (h : Q.val * D = Pᵀ * Q.val * P)
    (hx : Xᵀ * Q.val = -(Q.val * X)) (hy : Yᵀ * Q.val = -(Q.val * Y))
    (hp : X * P = P * Y) : D * Y = Y * D := by
  have ht := congrArg Matrix.transpose hp
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at ht
  apply Q.mul_right_inj.mp
  rw [← mul_assoc, h, ← mul_assoc Q.val Y, ← neg_eq_iff_eq_neg.mpr hy,
    neg_mul, mul_assoc Yᵀ, h, ← mul_assoc, ← mul_assoc Yᵀ, ← ht, mul_assoc Pᵀ Xᵀ, hx]
  simp only [mul_assoc, neg_mul, mul_neg, neg_neg, hp]

private theorem correction (Q W : Mˣ) (P X Y : M) (h : Q.val * (W.val * W.val) = Pᵀ * Q.val * P)
    (hs : W.valᵀ * Q.val = Q.val * W.val) (hc : W.val * Y = Y * W.val)
    (hp : X * P = P * Y) :
    let S := P * (W⁻¹).val
    Sᵀ * Q.val * S = Q.val ∧ X * S = S * Y := by
  let S := P * (W⁻¹).val
  have e : S * W.val = P := by simp [S, mul_assoc]
  constructor
  · apply W.mul_left_inj.mp
    apply ((Matrix.isUnit_transpose _).mpr W.isUnit).mul_right_inj.mp
    change W.valᵀ * (Sᵀ * Q.val * S * W.val) = _
    rw [← mul_assoc Q.val] at h
    rw [← hs] at h
    rw [← mul_assoc W.valᵀ Q.val, h, ← mul_assoc, ← mul_assoc, ← mul_assoc W.valᵀ Sᵀ,
      ← Matrix.transpose_mul, e, mul_assoc, e]
  · apply W.mul_left_inj.mp
    change X * S * W.val = S * Y * W.val
    rw [mul_assoc, e, hp, mul_assoc, ← hc, ← mul_assoc, e]

variable [TopologicalSpace F] [IsTopologicalRing F]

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

end Root

open scoped Matrix.Norms.Operator in
private theorem matrix_chart {d : ℕ} {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃ e : OpenPartialHomeomorph (Matrix (Fin d) (Fin d) F) (Matrix (Fin d) (Fin d) F),
      1 ∈ e.source ∧ ∀ x, e x = x * x := by
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_complete F
  exact @square_chart F (Matrix (Fin d) (Fin d) F) _ _ _ _
    (inferInstanceAs (CompleteSpace (Fin d → Fin d → F)))

section Lifting
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) F

private theorem isometries (Q : Mˣ) (hs : Q.valᵀ = Q.val ∨ Q.valᵀ = -Q.val)
    {Y : M} (hy : Yᵀ * Q.val = -(Q.val * Y)) (h : ∀ k : ℕ, Y ^ k = 0 ↔ d ≤ k) :
    ∃ a : M → Mˣ, Tendsto a (𝓝 Y) (𝓝 1) ∧
      ∀ᶠ X in 𝓝 Y, IsNilpotent X → Xᵀ * Q.val = -(Q.val * X) →
        (a X).valᵀ * Q.val * (a X).val = Q.val ∧ X * (a X).val = (a X).val * Y := by
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : IsModuleTopology F M := isModuleTopology_matrix F _ _
  obtain ⟨P,hp,hpX⟩ := frame_map h
  obtain ⟨e,he,hsq⟩ := matrix_chart (d := d) (F := F)
  have tr {r : M → M} (hr : Tendsto r (𝓝 Y) (𝓝 1)) :
      Tendsto (fun X => (r X)ᵀ) (𝓝 Y) (𝓝 (1 : M)) := by
    have htr : Continuous (fun Z : M => Zᵀ) := continuous_id.matrix_transpose
    simpa only [Matrix.transpose_one] using! (htr.tendsto 1).comp hr
  let D : M → M := fun X => (Q⁻¹).val * (P X)ᵀ * Q.val * P X
  have hd : Tendsto D (𝓝 Y) (𝓝 (e 1)) := by
    simpa only [hsq, Matrix.transpose_one, mul_one, Units.inv_mul] using!
      (((tendsto_const_nhds (x := (Q⁻¹).val)).mul (tr hp)).mul
        (tendsto_const_nhds (x := Q.val))).mul hp
  obtain ⟨W,hw,hw'⟩ := BaseChange.finiteAlgebra_exists_tendsto_unit (F := F) (a := (1 : Mˣ))
    ((e.tendsto_symm he).comp hd)
  have w : Tendsto (fun X => (W X).val) (𝓝 Y) (𝓝 (1 : M)) :=
    (Units.continuous_val.tendsto 1).comp hw
  have wt : Tendsto (fun X => (W X).valᵀ) (𝓝 Y) (𝓝 (1 : M)) := tr w
  have hP : Tendsto (fun X => P X * ((W X)⁻¹).val) (𝓝 Y) (𝓝 (1 : M)) := by
    have wi := (Units.continuous_val.tendsto _).comp hw.inv
    simpa only [inv_one, Units.val_one, one_mul] using! hp.mul wi
  obtain ⟨a,ha,ha'⟩ := BaseChange.finiteAlgebra_exists_tendsto_unit (F := F) (a := (1 : Mˣ)) hP
  have hn : IsNilpotent Y := ⟨d, (h _).mpr le_rfl⟩
  obtain ⟨J,hJ⟩ := hn.isUnit_add_one
  refine ⟨a,ha,?_⟩
  filter_upwards [ha', hw', hd.eventually (e.open_target.mem_nhds (e.map_source he)),
    root_relation e he hsq Q w wt, root_relation e he hsq J w w]
    with X hA hW hD ht hc hx hxQ
  have hh : Q.val * ((W X).val * (W X).val) = (P X)ᵀ * Q.val * P X := by
    rw [← hsq, hW, Function.comp_apply, e.right_inv hD]
    simp only [D, ← mul_assoc, Units.mul_inv, one_mul]
  have hself := self_adjoint Q _ _ hh hs
  rw [Matrix.transpose_mul] at hself
  have hcomm := commutes Q _ _ _ _ hh hxQ hy (hpX X hx)
  have hcomm' := hc (by rw [hJ, mul_add, add_mul, hcomm, one_mul, mul_one])
  rw [hJ, mul_add, add_mul, one_mul, mul_one, add_left_inj] at hcomm'
  rw [hA]
  exact correction Q _ _ _ _ hh (ht hself) hcomm' (hpX X hx)

end Lifting

section Points
variable {F : Type} [Field F] {b : Family} {n : ℕ}

private theorem symmetry (b : Family) (n : ℕ) :
    (gram b n F)ᵀ = gram b n F ∨ (gram b n F)ᵀ = -gram b n F := by
  cases b with
  | oddSO =>
    left
    ext i j
    simp [gram, show i = j.rev ↔ j = i.rev from Fin.rev_eq_iff.symm.trans eq_comm]
  | sp =>
    right
    ext i j
    by_cases h : j = i.rev
    · subst j
      have hi : n ≤ i.rev.val ↔ ¬ n ≤ i.val := by
        have hl : i.val < 2*n := i.isLt
        change n ≤ 2*n - (i.val + 1) ↔ ¬ n ≤ i.val
        omega
      simp only [Matrix.transpose_apply, gram, Matrix.of_apply, Fin.rev_rev, ite_true,
        Matrix.neg_apply, true_and, hi]
      by_cases hh : n ≤ i.val <;> simp [hh]
    · have hi : i ≠ j.rev := fun e => h (Fin.rev_eq_iff.mpr e).symm
      simp [gram, h, hi]

private theorem point_mem (u : GeneralLinear (size b n) F)
    (hi : u.valᵀ * gram b n F * u.val = gram b n F) (hd : u.val.det ≠ -1) :
    u ∈ points b n F := by
  rw [points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id]
  refine ⟨hi, ?_⟩
  split
  · apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change u.val.det = 1
    have hQ : IsUnit (gram b n F) := by
      rw [← coe_gramUnit]
      exact (gramUnit b n F).isUnit
    have hdet := congrArg Matrix.det hi
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
    have he : u.val.det ^ 2 = 1 := by
      apply ((Matrix.isUnit_iff_isUnit_det _).mp hQ).mul_left_inj.mp
      rw [one_mul, sq, mul_assoc, mul_comm _ (gram b n F).det, ← mul_assoc]
      exact hdet
    exact (sq_eq_one_iff.mp he).resolve_right hd
  · exact Subgroup.mem_top _

attribute [local instance] adjointAction

private theorem nil_action (g : points b n F) (Z : lieSpace b n F) (hz : IsNilpotent Z.val) :
    IsNilpotent (g • Z).val := by
  let e : Mat b n F ≃ₐ[F] Mat b n F :=
    MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct g.val)
  exact hz.map e

variable [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem section_at (Y : lieSpace b n F) (h : ∀ k : ℕ, Y.val ^ k = 0 ↔ size b n ≤ k) :
    ∃ a : lieSpace b n F → points b n F, a Y = 1 ∧ ContinuousAt a Y ∧
      ∀ᶠ X in 𝓝 Y, IsNilpotent X.val → a X • Y = X := by
  classical
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let Q : (Mat b n F)ˣ := gramUnit b n F
  have hQ : Q.val = gram b n F := coe_gramUnit
  have skew (X : lieSpace b n F) : X.valᵀ * Q.val = -(Q.val * X.val) := by
    rw [hQ]
    exact eq_neg_of_add_eq_zero_left X.property
  obtain ⟨u,hu,hu'⟩ := isometries Q (by rw [hQ]; exact symmetry b n) (skew Y) h
  let a (X : lieSpace b n F) : points b n F :=
    if hx : u X.val ∈ points b n F then ⟨u X.val,hx⟩ else 1
  have ha : Tendsto a (𝓝 Y) (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    intro U hU
    have h1 : (1 : (Mat b n F)ˣ) ∈ U := mem_of_mem_nhds hU
    have ht : Tendsto (fun X : lieSpace b n F => u X.val) (𝓝 Y) (𝓝 1) :=
      hu.comp (continuous_subtype_val.tendsto Y)
    change {X | (a X).val ∈ U} ∈ 𝓝 Y
    filter_upwards [show {X | u X.val ∈ U} ∈ 𝓝 Y from ht hU] with X hx
    unfold a
    split
    · exact hx
    · exact h1
  have ha1 : a Y = 1 := tendsto_nhds_unique (tendsto_pure_nhds a Y) (ha.mono_left (pure_le_nhds Y))
  refine ⟨a,ha1,by rwa [ContinuousAt,ha1],?_⟩
  have hdet : Tendsto (fun X => (u X).val.det) (𝓝 Y.val) (𝓝 1) := by
    simpa only [Units.val_one, Matrix.det_one] using!
      ((Units.continuous_val.matrix_det.tendsto 1).comp hu)
  have hd : ∀ᶠ X in 𝓝 Y.val, (u X).val.det ≠ -1 :=
    hdet.eventually (isOpen_ne_fun continuous_id continuous_const |>.eventually_mem
      (show (1 : F) ≠ -1 by norm_num))
  filter_upwards [(continuous_subtype_val.tendsto Y).eventually (hu'.and hd)] with X hx hn
  obtain ⟨hi,hc⟩ := hx.1 hn (skew X)
  rw [hQ] at hi
  have hm := point_mem (b := b) (n := n) (u X.val) hi hx.2
  apply Subtype.ext
  change (a X).val.val * Y.val * ((a X).val⁻¹).val = X.val
  have he : (a X).val = u X.val := by simp [a,hm]
  rw [he, ← hc, mul_assoc, Units.mul_inv, mul_one]

end Points
end CyclicOrbit

/-- A small neighborhood of a cyclic nilpotent meets no other rational
nilpotent orbit. Extension by zero then separates all their distributions. -/
theorem splitOrbitOpen : SplitOrbitOpenStatement := by
  intro F _ _ _ _ _ b n G Y hY
  let _ := adjointAction b n F
  let _ := t2Space_of_finiteDimensional F F
  obtain ⟨a,h1,hc,h⟩ := CyclicOrbit.section_at Y hY
  refine ⟨⟨a,h1,hc,h⟩,?_⟩
  intro Z hn hz _ ν D hD
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp h
  have hmiss (g : G) : g⁻¹ • Z ∉ U := by
    intro hg
    have he : a (g⁻¹ • Z) • Y = g⁻¹ • Z := hU hg (CyclicOrbit.nil_action _ _ hn)
    apply hz
    refine ⟨(a (g⁻¹ • Z))⁻¹ * g⁻¹, ?_⟩
    change ((a (g⁻¹ • Z))⁻¹ * g⁻¹) • Z = Y
    rw [mul_smul, inv_smul_eq_iff]
    exact he.symm
  apply (Distribution.not_mem_support_iff D Y).mpr
  refine ⟨U,ho,hy,?_⟩
  ext φ
  change D (SchwartzBruhat.extendZero ho φ) = 0
  have he : orbitFunction G Z (SchwartzBruhat.extendZero ho φ) = fun _ => (0 : ℂ) := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => exact SchwartzBruhat.extendZero_apply_of_not_mem ho φ (hmiss g)
  rw [hD, orbitalIntegral, he, integral_zero]

end Langlands.Endoscopy.SplitBC
