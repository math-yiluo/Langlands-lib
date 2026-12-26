import Langlands.Endoscopy.Tempered.EvenPowerFrameStatement
import Langlands.Endoscopy.Tempered.PfaffianDirectionProof
import Langlands.Endoscopy.Tempered.CentralizerFrameProof
import Langlands.Endoscopy.Tempered.EvenNilConvergenceProof
import Langlands.Endoscopy.Generic.EvenRegularRankProof
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Pfaffian and odd powers as a moving centralizer frame -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open _root_.Matrix Generic Tempered Filter HarmonicAnalysis Module
open scoped _root_.Topology Matrix.Norms.Elementwise RightActions
namespace EvenPowerFrame

attribute [local instance] UltrametricMatrix.isUltrametricDist

section
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField F]
  [IsUltrametricDist F]

private local instance supRing : NormedRing (Matrix ι ι F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι F)),
    (inferInstance : Ring (Matrix ι ι F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Matrix ι ι F) :=
  { (inferInstance : Algebra F (Matrix ι ι F)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace F] :
    @CompleteSpace (Matrix ι ι F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → F))
end

attribute [local instance] supRing supAlgebra supComplete
variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
  [IsUltrametricDist F] {m : ℕ} {d : Fˣ}

private theorem degrees (m : ℕ) : (∑ j, 2 * evenDegree m j) = 2*m*(m+1) := by
  have hs (n : ℕ) : (∑ i : Fin n, 2 * (2*i.val + 1)) = 2*n*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      ring
  rw [Fintype.sum_option]
  simp only [evenDegree, Option.elim_none, Option.elim_some, hs]
  ring

omit [CompleteSpace F] [CharZero F] [IsUltrametricDist F] in
private theorem odd (x : lieSpace m d) (n : ℕ) : x.val ^ (2*n + 1) ∈ lieSpace m d := by
  let B := gram m d
  have hx : x.valᵀ * B = -(B * x.val) := eq_neg_of_add_eq_zero_left x.property
  have he (k : ℕ) : x.valᵀ ^ k * B = B * (-x.val) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hx, ← mul_neg, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  change (x.val ^ (2*n + 1))ᵀ * B + B * _ = 0
  rw [transpose_pow, he, (show Odd (2*n + 1) from ⟨n, rfl⟩).neg_pow, mul_neg, neg_add_cancel]

omit [CompleteSpace F] [CharZero F] [IsUltrametricDist F] in
private theorem power_deriv {Y R : Type} [NormedAddCommGroup Y] [NormedSpace F Y]
    [NormedRing R] [NormedAlgebra F R] (i : Y →L[F] R) (T : R →L[F] F)
    (cyc : ∀ a b, T (a * b) = T (b * a)) (x : Y) (k : ℕ) :
    ∃ q : Y →L[F] F, HasStrictFDerivAt (fun w => T (i w ^ (k+1))) q x ∧
      ∀ y, q y = ((k+1 : ℕ) : F) * T (i x ^ k * i y) := by
  have h := T.hasStrictFDerivAt.comp x (i.hasStrictFDerivAt.pow' (k+1))
  refine ⟨_, h, fun y => ?_⟩
  rw [ContinuousLinearMap.comp_apply, _root_.sum_apply, map_sum]
  have he (a : ℕ) (ha : a ∈ Finset.range (k+1)) :
      T ((i x ^ ((k + 1).pred - a) •> i <• i x ^ a) y) = T (i x ^ k * i y) := by
    have hle : a ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    change T (i x ^ (k-a) * i y * i x ^ a) = _
    rw [cyc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [CompleteSpace F] [IsUltrametricDist F] in
private theorem full (x : lieSpace m d) (hn : IsNilpotent x.val) (ht : x.val ^ (2*m) ≠ 0)
    (c : (Option (Fin m) → F) →L[F] lieSpace m d) (hi : Function.Injective c)
    (hc : ∀ b, Commute (c b).val x.val) : ∀ z : lieSpace m d, Commute z.val x.val → z ∈ c.range := by
  let D := (LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace m d).subtype
  have hd : finrank F D.range = 2*m*(m+1) := (evenRegularRank F m d x hn).2.mpr ht
  have hk : finrank F D.ker = m+1 := by
    have h := D.finrank_range_add_finrank_ker
    rw [hd, EvenLowerRank.dimension m d] at h
    exact Nat.add_left_cancel (h.trans (by ring))
  have hle : c.range ≤ D.ker := by
    rintro _ ⟨b, rfl⟩
    exact sub_eq_zero.mpr (hc b).symm.eq
  have he : c.range = D.ker := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj hi, hk, finrank_fintype_fun_eq_card]
    simp)
  intro z hz
  rw [he]
  exact sub_eq_zero.mpr hz.symm.eq

private theorem local_frame (x : lieSpace m d) (hn : IsNilpotent x.val) (ht : x.val ^ (2*m) ≠ 0)
    (C : lieSpace m d → (Option (Fin m) → F) →L[F] lieSpace m d) (hc : Continuous C)
    (hi : Function.Injective (C x)) (hcomm : ∀ w b, Commute (C w b).val w.val)
    (q : lieSpace m d →L[F] (Option (Fin m) → F))
    (hker : ∀ y, q y = 0 ↔ ∀ b, trace ((C x b).val * y.val) = 0) :
    (∀ᶠ w in 𝓝 x, ∀ z : lieSpace m d, Commute z.val w.val ↔ z ∈ (C w).range) ∧
    ∃ D : lieSpace m d →L[F] lieSpace m d, (∀ z, (D z).val = x.val * z.val - z.val * x.val) ∧
      q.range = ⊤ ∧ q.ker = D.range := by
  obtain ⟨hh, he⟩ := centralizerFrame (lieSpace m d).subtypeL (traceLinearMap (Index m) F F)
    x C q Subtype.val_injective trace_mul_comm
    (fun y h => Subtype.ext (NilConvergence.nondegenerate y.val y.property
      (fun z hz => h ⟨z,hz⟩)))
    (fun z => ⟨⟨_,NilConvergence.comm _ x.property _ z.property⟩,rfl⟩)
    hi hc.continuousAt (full x hn ht _ hi (hcomm x)) (.of_forall hcomm) hker
  exact ⟨he, hh⟩

omit [CompleteSpace F] [CharZero F] [IsUltrametricDist F] in
private theorem coordinates {Y J : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [Fintype J]
    (v : Y → J → Y) (hv : ∀ j, Continuous (fun x => v x j)) :
    ∃ C : Y → (J → F) →L[F] Y, Continuous C ∧ ∀ x b, C x b = ∑ j, b j • v x j := by
  let p := fun j : J => ContinuousLinearMap.proj (R := F) (φ := fun _ : J => F) j
  let A := fun j : J => ContinuousLinearMap.smulRightL F (J → F) Y (p j)
  let C := fun x : Y => ∑ j : J, A j (v x j)
  refine ⟨C, continuous_finsetSum _ (fun j _ => (A j).continuous.comp (hv j)), ?_⟩
  intro x b
  unfold C
  rw [_root_.sum_apply]
  rfl

end EvenPowerFrame
open EvenPowerFrame
attribute [local instance] supRing supAlgebra supComplete

set_option maxHeartbeats 1500000 in
theorem evenPowerFrame : EvenPowerFrameStatement := by
  intro F _ _ _ _ m d Y χ J
  let _ := evenAdjoint m d
  let B := gram m d
  let R := Matrix (Index m) (Index m) F
  let i := (lieSpace m d).subtypeL
  let T := (traceLinearMap (Index m) F F).toContinuousLinearMap
  obtain ⟨Z, hcZ, hZ⟩ := pfaffianDirection m (evenPairs m) B (EvenLowerRank.gram_symm m d)
    ((isUnit_iff_isUnit_det B).mp (EvenLowerRank.gram_unit m d))
  have hx (x : Y) : x.valᵀ * B = -(B * x.val) := eq_neg_of_add_eq_zero_left x.property
  let v : Y → J → R := fun x j => j.elim (Z x.val) (fun a => x.val ^ (2*a.val + 1))
  have hv (x : Y) (j : J) : v x j ∈ Y := by
    cases j with
    | none =>
      change (Z x.val)ᵀ * B + B * Z x.val = 0
      rw [(hZ x.val).2.1, neg_add_cancel]
    | some j => exact odd x j.val
  have hvc (j : J) : Continuous (fun x : Y => v x j) := by
    cases j with
    | none => exact hcZ.comp continuous_subtype_val
    | some j => exact continuous_subtype_val.pow (2*j.val+1)
  obtain ⟨C, hc, hc'⟩ := coordinates (F := F) (fun (x : Y) j => (⟨v x j, hv x j⟩ : Y))
    (fun j => (hvc j).subtype_mk _)
  have hC (x : Y) (b : J → F) : (C x b).val = ∑ j, b j • v x j := by
    change i (C x b) = _
    rw [hc', map_sum]
    rfl
  have hsingle (x : Y) (j : J) : (C x (Pi.single j 1)).val = v x j := by
    rw [hC]
    simp [Pi.single_apply]
  have hcomm (x : Y) (b : J → F) : Commute (C x b).val x.val := by
    rw [hC]
    apply Commute.sum_left
    intro j _
    apply Commute.smul_left
    cases j with
    | none => exact ((hZ x.val).2.2.2.2 (hx x)).1
    | some j => exact (Commute.refl x.val).pow_left (2*j.val+1)
  let a : J → F := fun j => j.elim 1 (fun l => ((2*l.val+1+1 : ℕ) : F))
  have hder (x : Y) (j : J) : ∃ q : Y →L[F] F, HasStrictFDerivAt (fun w => χ w j) q x ∧
      ∀ y, q y = a j * trace (v x j * y.val) := by
    cases j with
    | none =>
      obtain ⟨q,hq,he⟩ := (hZ x.val).1
      refine ⟨_, hq.comp x i.hasStrictFDerivAt, fun y => ?_⟩
      change q y.val = 1 * trace (Z x.val * y.val)
      rw [one_mul, he _ (hx y)]
    | some j => exact power_deriv i T trace_mul_comm x (2*j.val+1)
  choose q hq hval using hder
  let Q := fun x => ContinuousLinearMap.pi (q x)
  have hQ (x : Y) : HasStrictFDerivAt χ (Q x) x := hasStrictFDerivAt_pi.mpr (hq x)
  have hconj (g : evenPoints m d) (x : Y) := (hZ x.val).2.2.2.1 g.val.val (g.val⁻¹).val
    (Units.mul_inv _) (Units.inv_mul _) g.property.1 g.property.2
  have hpow (g : evenPoints m d) (x : Y) (k : ℕ) :
      (g • x).val ^ k = g.val.val * x.val ^ k * (g.val⁻¹).val := Units.conj_pow g.val x.val k
  refine ⟨continuous_iff_continuousAt.mpr fun x => (hQ x).continuousAt, ?_, ?_, degrees m,
    C, hc, ?_, ?_, hcomm, ?_⟩
  · intro g x
    funext j
    cases j with
    | none => exact (hconj g x).1
    | some j =>
      change trace ((g • x).val ^ (2*j.val+1+1)) = trace (x.val ^ (2*j.val+1+1))
      rw [hpow, trace_mul_cycle, Units.inv_mul, one_mul]
  · intro u x y he
    funext j
    have hj := congrFun he j
    cases j with
    | none =>
      change pfaffianSum (evenPairs m) (B * x.val) = pfaffianSum (evenPairs m) (B * y.val) at hj
      change pfaffianSum (evenPairs m) (B * (u.val • x.val)) =
        pfaffianSum (evenPairs m) (B * (u.val • y.val))
      rw [Matrix.mul_smul, Matrix.mul_smul, (pfaffianSum_laws _ _).2,
        (pfaffianSum_laws _ (B * y.val)).2, hj]
    | some j =>
      let k := 2*j.val+1+1
      change trace (x.val ^ k) = trace (y.val ^ k) at hj
      change trace ((u.val • x.val) ^ k) = trace ((u.val • y.val) ^ k)
      rw [smul_pow, smul_pow, trace_smul, trace_smul, hj]
  · intro g x b
    apply Subtype.ext
    change g.val.val * (C x b).val * (g.val⁻¹).val = (C (g • x) b).val
    rw [hC, hC, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    cases j with
    | none => exact (hconj g x).2.symm
    | some j => exact (hpow g x (2*j.val+1)).symm
  · intro u x b
    apply Subtype.ext
    change (C (u • x) b).val = (C x (fun j => u.val ^ evenDegree m j * b j)).val
    rw [hC, hC]
    apply Finset.sum_congr rfl
    intro j _
    have he : v (u • x) j = u.val ^ evenDegree m j • v x j := by
      cases j with
      | none => exact (hZ x.val).2.2.1 u.val u.ne_zero
      | some j => exact smul_pow u.val x.val (2*j.val+1)
    rw [he, smul_smul, mul_comm (b j)]
  · intro x
    refine ⟨Q x, hQ x, fun y j => ?_, ?_⟩
    · change q x j y = a j * trace ((C x (Pi.single j 1)).val * y.val)
      rw [hsingle]
      exact hval x j y
    intro hn ht
    have hind : LinearIndependent F (v x) := ((hZ x.val).2.2.2.2 (hx x)).2
      (evenRegularRank F m d x hn).1 ht
    have hi : Function.Injective (C x) := by
      apply (LinearMap.ker_eq_bot (f := (C x).toLinearMap)).mp
      apply LinearMap.ker_eq_bot'.mpr
      intro b hb
      change C x b = 0 at hb
      have he := hC x b
      rw [hb] at he
      exact funext (Fintype.linearIndependent_iff.mp hind b he.symm)
    refine ⟨hi, local_frame x hn ht C hc hi hcomm (Q x) ?_⟩
    intro y
    constructor
    · intro hy b
      change trace ((C x b).val * y.val) = 0
      rw [hC, Finset.sum_mul, trace_sum]
      apply Finset.sum_eq_zero
      intro j _
      have h : q x j y = 0 := congrFun hy j
      rw [hval] at h
      have ha : a j ≠ 0 := by
        cases j with
        | none => exact one_ne_zero
        | some j => exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [Matrix.smul_mul, trace_smul, (mul_eq_zero.mp h).resolve_left ha, smul_zero]
    · intro hy
      funext j
      have h : trace ((C x (Pi.single j 1)).val * y.val) = 0 := hy (Pi.single j 1)
      rw [hsingle] at h
      change q x j y = 0
      rw [hval, h, mul_zero]

end Langlands.Endoscopy.EvenOrthogonal
