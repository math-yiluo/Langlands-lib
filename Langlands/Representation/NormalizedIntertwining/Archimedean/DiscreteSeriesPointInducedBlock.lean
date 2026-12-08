import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation

/-!
# Induced modules as coefficient blocks

The compact-finite functions of an induction have moderate growth. The smooth
induced functions whose right derivatives have moderate growth form a block
with exactly the original compact-finite space.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor MajorantIntegrability

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private def polynomialGrowth {X : Type} (H : X → ℝ) (hH : ∀ x, 1 ≤ H x) :
    Submodule ℂ (X → ℂ) where
  carrier := {f | ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * H x ^ d}
  zero_mem' := ⟨0, 0, le_rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨C, r, hC, hf⟩ ⟨D, t, hD, hg⟩
    refine ⟨C + D, max r t, add_nonneg hC hD, fun x => ?_⟩
    refine (norm_add_le _ _).trans (add_le_add (hf x) (hg x)) |>.trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hH x) (le_max_left _ _)) hC)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hH x) (le_max_right _ _)) hD)
  smul_mem' := by
    rintro c f ⟨C, d, hC, hf⟩
    refine ⟨‖c‖ * C, d, mul_nonneg (norm_nonneg _) hC, fun x => ?_⟩
    exact (norm_mul_le c (f x)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _))

private theorem polynomialGrowth_mul {X : Type} {H : X → ℝ} {hH : ∀ x, 1 ≤ H x}
    {f g : X → ℂ} (hf : f ∈ polynomialGrowth H hH) (hg : g ∈ polynomialGrowth H hH) :
    (fun x => f x * g x) ∈ polynomialGrowth H hH := by
  obtain ⟨C, r, hC, hf⟩ := hf
  obtain ⟨D, t, hD, hg⟩ := hg
  refine ⟨C * D, r + t, mul_nonneg hC hD, fun x => ?_⟩
  calc ‖f x * g x‖ ≤ (C * H x ^ r) * (D * H x ^ t) :=
        (norm_mul_le _ _).trans (mul_le_mul (hf x) (hg x) (norm_nonneg _)
          (mul_nonneg hC (pow_nonneg (zero_le_one.trans (hH x)) _)))
    _ = _ := by rw [pow_add]; ring

private theorem polynomialGrowth_prod {X I : Type} [Fintype I] {H : X → ℝ} {hH : ∀ x, 1 ≤ H x}
    (f : I → X → ℂ) (hf : ∀ i, f i ∈ polynomialGrowth H hH) :
    (fun x => ∏ i, f i x) ∈ polynomialGrowth H hH := by
  classical
  have h (s : Finset I) : (fun x => ∏ i ∈ s, f i x) ∈ polynomialGrowth H hH := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, zero_le_one, by simp⟩
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact polynomialGrowth_mul (hf i) ih
  exact h Finset.univ

private theorem polynomialGrowth_comp {X Y : Type} {H : X → ℝ} {H' : Y → ℝ}
    {hH : ∀ x, 1 ≤ H x} {hH' : ∀ y, 1 ≤ H' y} {f : X → ℂ}
    (hf : f ∈ polynomialGrowth H hH) (p : Y → X) {A : ℝ} (hA : 0 ≤ A)
    (hp : ∀ y, H (p y) ≤ A * H' y) : (f ∘ p) ∈ polynomialGrowth H' hH' := by
  obtain ⟨C, d, hC, hf⟩ := hf
  refine ⟨C * A ^ d, d, mul_nonneg hC (pow_nonneg hA _), fun y => ?_⟩
  refine (hf (p y)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hH _)) (hp y) _) hC

private abbrev matrixGrowth (F : Type) [RCLike F] (n : ℕ) :=
  polynomialGrowth (unitHeight : GeneralLinear n F → ℝ) one_le_unitHeight

private theorem detCharacter_mem_matrixGrowth (n : ℕ) (z : ℂ) :
    detCharacter F n z ∈ matrixGrowth F n := by
  obtain ⟨d, hd⟩ := exists_nat_ge |z.re|
  let r := Module.finrank ℝ F
  refine ⟨(n.factorial : ℝ) ^ (r * d), n * r * d, by positivity, fun g => ?_⟩
  let a (g : GeneralLinear n F) : ℝ := ((normalizedDeterminantAbs F n g : ℝ≥0) : ℝ)
  let A := ((n.factorial : ℝ) * unitHeight g ^ n) ^ r
  have ha (u : GeneralLinear n F) : 0 < a u := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hb (u : GeneralLinear n F) : a u ≤ ((n.factorial : ℝ) * unitHeight u ^ n) ^ r := by
    rw [show a u = ‖u.val.det‖ ^ r from normalizedDeterminantAbs_apply F n u]
    exact pow_le_pow_left₀ (norm_nonneg _) (HeightBound.norm_det_le fun i j =>
      (HeightBound.norm_apply_le_norm u.val i j).trans (norm_val_le_unitHeight u)) _
  have hfact : (1 : ℝ) ≤ n.factorial := by exact_mod_cast (Nat.factorial_pos n)
  have hA : 1 ≤ A := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hfact
    (one_le_pow₀ (one_le_unitHeight g)))
  have haInv : a g⁻¹ = (a g)⁻¹ := by simp [a]
  have hInv : (a g)⁻¹ ≤ A := by simpa only [haInv, unitHeight_inv] using hb g⁻¹
  change ‖((a g : ℝ) : ℂ) ^ z‖ ≤ _
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (ha g)]
  have hbound : a g ^ z.re ≤ A ^ |z.re| := by
    by_cases hz : 0 ≤ z.re
    · rw [abs_of_nonneg hz]
      exact Real.rpow_le_rpow (ha g).le (hb g) hz
    · have hneg : 0 ≤ -z.re := neg_nonneg.mpr (le_of_not_ge hz)
      rw [abs_of_nonpos (le_of_not_ge hz)]
      calc a g ^ z.re = (a g)⁻¹ ^ (-z.re) := by
            rw [Real.inv_rpow (ha g).le, Real.rpow_neg (ha g).le, inv_inv]
        _ ≤ A ^ (-z.re) := Real.rpow_le_rpow (inv_nonneg.mpr (ha g).le) hInv hneg
  refine hbound.trans ?_
  have hpow := Real.rpow_le_rpow_of_exponent_le hA hd
  rw [Real.rpow_natCast] at hpow
  simpa only [A, ← pow_mul, mul_pow, Nat.mul_assoc] using hpow

private theorem blockHeight_le (m : B.Levi F) (i : Fin B.length) :
    unitHeight (m i) ≤ (B.size i + 1 : ℝ) * unitHeight (B.leviEmbedding F m) := by
  have hn (p : B.Levi F) : ‖(p i).val‖ ≤ (B.size i : ℝ) * unitHeight (B.leviEmbedding F p) :=
    HeightBound.norm_le_of_apply_le (zero_le_one.trans (one_le_unitHeight _)) fun a b => by
      rw [← B.leviEmbedding_apply_same F p i a b]
      exact (HeightBound.norm_apply_le_norm _ _ _).trans (norm_val_le_unitHeight _)
  have hi := hn m⁻¹
  rw [map_inv, unitHeight_inv] at hi
  have h := one_le_unitHeight (B.leviEmbedding F m)
  unfold unitHeight at ⊢
  apply max_le
  · change 1 ≤ (B.size i + 1 : ℝ) * unitHeight (B.leviEmbedding F m)
    exact one_le_mul_of_one_le_of_one_le (by exact le_add_of_nonneg_left (Nat.cast_nonneg _)) h
  · apply max_le
    · exact (hn m).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans h))
    · exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans h))

private abbrev leviGrowth (F : Type) [RCLike F] (B : BlockShape N) :=
  polynomialGrowth (fun m : B.Levi F => unitHeight (B.leviEmbedding F m))
    (fun _ => one_le_unitHeight _)

set_option maxHeartbeats 1600000 in
private theorem leviProduct_le_growth (π : Blocks F B) : leviProduct π ≤ leviGrowth F B := by
  rw [leviProduct_eq_leviSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  apply polynomialGrowth_prod (fun i (m : B.Levi F) => (w i).val (m i))
  intro i
  obtain ⟨C, d, hg⟩ := (π i).moderateGrowth (w i).val (w i).property
  have hw : (w i).val ∈ matrixGrowth F (B.size i) :=
    ⟨max C 0, d, le_max_right _ _, fun x => (hg x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans (one_le_unitHeight _)) _))⟩
  exact polynomialGrowth_comp hw (fun m : B.Levi F => m i)
    (A := (B.size i + 1 : ℝ)) (by positivity) (fun m => blockHeight_le m i)

set_option maxHeartbeats 1600000 in
private theorem inducingCharacter_mem_leviGrowth (s : Fin B.length → ℂ) :
    inducingCharacter B s ∈ leviGrowth F B := by
  rw [inducingCharacter_eq_prodFun]
  apply polynomialGrowth_prod
    (fun i (m : B.Levi F) => detCharacter F (B.size i) (s i + (blockHalfExponent B.size i : ℂ)) (m i))
  intro i
  exact polynomialGrowth_comp (detCharacter_mem_matrixGrowth (F := F) (B.size i)
    (s i + (blockHalfExponent B.size i : ℂ))) (fun m : B.Levi F => m i)
    (A := (B.size i + 1 : ℝ)) (by positivity) (fun m => blockHeight_le m i)

set_option maxHeartbeats 2200000 in
private theorem inducedKFinite_mem_matrixGrowth (π : Blocks F B) (s : Fin B.length → ℂ)
    (f : inducedKFinite π s) : f.val ∈ matrixGrowth F N := by
  let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (GeneralLinear N F) k.val f.val)
  have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp f.property.2
  have hW : W ≤ inducedKFinite π s := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact rightTranslation_mem_kFiniteFunctions (inducedSpace π s) _
      (fun q _ _ hg => rightTranslation_mem_inducedSpace hg q) f.property k.property
  obtain ⟨t, e, he, hint⟩ := exists_interpolation W
  let X := B.parabolic F × unitaryCompact F N
  let H (z : X) := unitHeight (z.1.val * z.2.val)
  let M := polynomialGrowth H (fun _ => one_le_unitHeight _)
  have hm (z : X) : unitHeight (B.leviEmbedding F (B.leviProjection F z.1)) ≤
      (N + 1 : ℝ) * H z := by
    refine (unitHeight_leviEmbedding_leviProjection_le B z.1).trans ?_
    calc unitHeight z.1.val = unitHeight ((z.1.val * z.2.val) * (z.2.val)⁻¹) := by rw [mul_inv_cancel_right]
      _ ≤ H z * unitHeight (z.2.val)⁻¹ := unitHeight_mul_le _ _
      _ ≤ (N + 1 : ℝ) * H z := by
        rw [mul_comm (N + 1 : ℝ), unitHeight_inv]
        exact mul_le_mul_of_nonneg_left (unitHeight_unitary_le z.2.property)
          (zero_le_one.trans (one_le_unitHeight _))
  have hb (y : GeneralLinear N F) : (fun z : X => e y z.1.val) ∈ M := by
    let b : inducedKFinite π s := ⟨e y, hW (he y)⟩
    have hb' (z : X) : e y z.1.val = inducingCharacter B s (B.leviProjection F z.1) *
        slice B s b.val 1 (B.leviProjection F z.1) := by
      have h := apply_parabolic_mul_unitary b z.1 1
      rw [OneMemClass.coe_one, mul_one] at h
      exact h
    rw [funext hb']
    refine polynomialGrowth_mul (polynomialGrowth_comp (inducingCharacter_mem_leviGrowth s)
      (fun z : X => B.leviProjection F z.1) (A := (N + 1 : ℝ)) (by positivity) hm) ?_
    exact polynomialGrowth_comp (leviProduct_le_growth π ((b.property.1.2 []).2 1))
      (fun z : X => B.leviProjection F z.1) (A := (N + 1 : ℝ)) (by positivity) hm
  have hcoeff (y : GeneralLinear N F) : (fun z : X => f.val (y * z.2.val)) ∈ M := by
    have hc : Continuous fun k : GeneralLinear N F => ‖f.val (y * k)‖ :=
      (f.property.1.1.continuous.comp (continuous_const.mul continuous_id)).norm
    have hk : IsCompact (unitaryCompact F N : Set (GeneralLinear N F)) :=
      isCompact_iff_compactSpace.mpr (compactSpace_unitaryCompact_rclike (F := F) N)
    obtain ⟨C, hC⟩ := (hk.image hc).bddAbove
    exact ⟨max C 0, 0, le_max_right _ _, fun z => by
      rw [pow_zero, mul_one]
      exact (hC ⟨z.2.val, z.2.property, rfl⟩).trans (le_max_left _ _)⟩
  have hform : (fun z : X => f.val (z.1.val * z.2.val)) =
      ∑ y ∈ t, fun z : X => f.val (y * z.2.val) * e y z.1.val := by
    funext z
    let g := Whittaker.rightTranslation ℂ (GeneralLinear N F) z.2.val f.val
    have h := congrFun (hint g (Submodule.subset_span ⟨z.2, rfl⟩)) z.1.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    exact h
  have hM : (fun z : X => f.val (z.1.val * z.2.val)) ∈ M := by
    rw [hform]
    exact Submodule.sum_mem _ fun y _ => polynomialGrowth_mul (hcoeff y) (hb y)
  obtain ⟨C, d, hC, hM⟩ := hM
  refine ⟨C, d, hC, fun g => ?_⟩
  obtain ⟨p, k, rfl⟩ := exists_parabolic_mul_unitary (B := B) g
  exact hM (p, k)

private def inducedBlockSpace (π : Blocks F B) (s : Fin B.length → ℂ) :
    Submodule ℂ (GeneralLinear N F → ℂ) where
  carrier := {f | f ∈ inducedSpace π s ∧ ∀ Xs, iteratedRightDerivative F Xs f ∈ matrixGrowth F N}
  zero_mem' := by
    refine ⟨(inducedSpace π s).zero_mem, fun Xs => ?_⟩
    have h : iteratedRightDerivative F Xs (0 : GeneralLinear N F → ℂ) = 0 := by
      induction Xs with
      | nil => rfl
      | cons X Xs ih =>
        change rightDerivative (matrixModel F N) X (iteratedRightDerivative F Xs 0) = 0
        rw [ih]
        simpa using rightDerivative_smul (contMDiff_const (c := (0 : ℂ))) (0 : ℂ) X
    rw [h]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨Submodule.add_mem _ hf hg, fun Xs => ?_⟩
    rw [iteratedRightDerivative_add hf.1 hg.1]
    exact Submodule.add_mem _ (hf' Xs) (hg' Xs)
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨Submodule.smul_mem _ c hf, fun Xs => ?_⟩
    rw [iteratedRightDerivative_smul hf.1]
    exact Submodule.smul_mem _ c (hf' Xs)

/-- The smooth functions of a normalized induction all of whose right
    derivatives have moderate growth, as a scalar coefficient block. -/
def normalizedInductionBlock (π : Blocks F B) (s : Fin B.length → ℂ) : Block F N where
  space := inducedBlockSpace π s
  smooth _ hf := hf.1.1
  translate g f hf := by
    refine ⟨rightTranslation_mem_inducedSpace hf.1 g, fun Xs => ?_⟩
    rw [iteratedRightDerivative_rightTranslation hf.1.1]
    exact polynomialGrowth_comp (hf.2 _) (fun x => x * g)
      (zero_le_one.trans (one_le_unitHeight g)) (fun x => by rw [mul_comm]; exact unitHeight_mul_le x g)
  derivative X f hf := by
    refine ⟨rightDerivative_mem_inducedSpace hf.1 X, fun Xs => ?_⟩
    change iteratedRightDerivative F Xs (iteratedRightDerivative F [X] f) ∈ _
    rw [← iteratedRightDerivative_append]
    exact hf.2 _
  moderateGrowth _ hf := by
    obtain ⟨C, d, _, h⟩ := hf.2 []
    exact ⟨C, d, h⟩

private theorem iteratedRightDerivative_mem_inducedKFinite {π : Blocks F B} {s : Fin B.length → ℂ}
    (Xs : List (Matrix (Fin N) (Fin N) F)) {f : GeneralLinear N F → ℂ}
    (hf : f ∈ inducedKFinite π s) : iteratedRightDerivative F Xs f ∈ inducedKFinite π s := by
  induction Xs with
  | nil => exact hf
  | cons X Xs ih =>
    let b : inducedKFinite π s := ⟨iteratedRightDerivative F Xs f, ih⟩
    have hb := (inducedLie π s (1 ⊗ₜ X) b).property
    rw [inducedLie, kFiniteLie_one_tmul_apply_coe] at hb
    exact hb

/-- The coefficient block of a normalized induction has the same compact-finite functions. -/
def NormalizedInductionBlockStatement : Prop :=
  ∀ (F : Type) [RCLike F] (N : ℕ) (B : BlockShape N) (π : Blocks F B) (s : Fin B.length → ℂ),
    (normalizedInductionBlock π s).KFinite = inducedKFinite π s

theorem normalizedInductionBlock_kFinite : NormalizedInductionBlockStatement := by
  intro F _ N B π s
  apply le_antisymm
  · intro f hf
    exact ⟨hf.1.1, hf.2⟩
  · intro f hf
    refine ⟨⟨hf.1, fun Xs => ?_⟩, hf.2⟩
    exact inducedKFinite_mem_matrixGrowth π s ⟨_, iteratedRightDerivative_mem_inducedKFinite Xs hf⟩

/-- Identify the compact-finite functions of the block with those of the induction. -/
def normalizedInductionBlockEquiv (π : Blocks F B) (s : Fin B.length → ℂ) :
    (normalizedInductionBlock π s).KFinite ≃ₗ[ℂ] inducedKFinite π s :=
  LinearEquiv.ofEq _ _ (normalizedInductionBlock_kFinite F N B π s)

@[simp]
theorem normalizedInductionBlockEquiv_apply_coe (π : Blocks F B) (s : Fin B.length → ℂ)
    (f : (normalizedInductionBlock π s).KFinite) :
    (normalizedInductionBlockEquiv π s f).val = f.val := rfl

theorem normalizedInductionBlockEquiv_intertwiner (π : Blocks F B) (s : Fin B.length → ℂ) :
    (normalizedInductionBlockEquiv π s).toLinearMap ∈ HarishChandraPair.coefficientIntertwiners
      (normalizedInductionBlock π s).gkRep (normalizedInductionBlock π s).gkLie
      (inducedRep π s) (inducedLie π s) := by
  refine HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun _ _ => Subtype.ext rfl, ?_⟩
  intro X f
  apply Subtype.ext
  change ((normalizedInductionBlock π s).gkLie X f).val =
    (inducedLie π s X (normalizedInductionBlockEquiv π s f)).val
  induction X using TensorProduct.inductionOn with
  | tmul z Y =>
    rw [Block.gkLie, inducedLie, kFiniteLie_tmul, kFiniteLie_tmul]
    rfl
  | add X Y hX hY =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add,
      Submodule.coe_add, hX, hY]

end Langlands.NormalizedIntertwining.Archimedean
