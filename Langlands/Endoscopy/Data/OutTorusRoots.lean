import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Weights of the compact torus in a star-stable matrix Lie algebra -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder
open Langlands.LinearLieGroup

namespace Langlands.Endoscopy.Data.OutTorusLattice

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The skew-Hermitian part of a complex matrix subspace. -/
def skew (g : Submodule ℂ Mat) : Submodule ℝ Mat where
  carrier := {X | X ∈ g ∧ Xᴴ = -X}
  add_mem' {X Y} hX hY := ⟨g.add_mem hX.1 hY.1, by
    rw [Matrix.conjTranspose_add, hX.2, hY.2, neg_add]⟩
  zero_mem' := ⟨g.zero_mem, by simp⟩
  smul_mem' r X hX := ⟨(g.restrictScalars ℝ).smul_mem r hX.1, by
    rw [Matrix.conjTranspose_smul, star_trivial, hX.2, smul_neg]⟩

/-- The real trace pairing on a matrix subspace. -/
def pairing (s : Submodule ℝ Mat) : LinearMap.BilinForm ℝ s :=
  LinearMap.mk₂ ℝ (fun X Y : s => ((X : Mat)ᴴ * (Y : Mat)).trace.re)
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

lemma pairing_comm {s : Submodule ℝ Mat} (X Y : s) : pairing s X Y = pairing s Y X := by
  change ((X : Mat)ᴴ * (Y : Mat)).trace.re = ((Y : Mat)ᴴ * (X : Mat)).trace.re
  have e := congrArg Complex.re (Matrix.trace_conjTranspose ((X : Mat)ᴴ * (Y : Mat)))
  simpa [Complex.star_def] using e.symm

lemma pairing_pos {s : Submodule ℝ Mat} {X : s} (h : X ≠ 0) : 0 < pairing s X X := by
  have hnn := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (X : Mat)).trace_nonneg
  refine lt_of_le_of_ne hnn.1 ?_
  intro he
  apply h
  apply Subtype.ext
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  exact Complex.ext he.symm hnn.2.symm

lemma trace_adjoint (A X Y : Mat) :
    ((A * X - X * A)ᴴ * Y).trace = (Xᴴ * (Aᴴ * Y - Y * Aᴴ)).trace := by
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, sub_mul, mul_sub,
    Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle Xᴴ Y Aᴴ]

/-- Multiplication by `-i` turns a skew-Hermitian matrix into a Hermitian matrix. -/
def herm (H : Mat) : Mat := (-Complex.I) • H

lemma herm_star {H : Mat} (hH : Hᴴ = -H) : (herm H)ᴴ = herm H := by
  simp [herm, hH]

lemma undo_herm (H : Mat) : Complex.I • herm H = H := by
  simp [herm, smul_smul]

variable {g : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
  {t : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)}

/-- A matrix in the joint weight space of `α`. -/
def HasWeight (t : Submodule ℝ Mat) (α : Module.Dual ℝ t) (X : Mat) : Prop :=
  ∀ H : t, herm (H : Mat) * X - X * herm (H : Mat) = α H • X

/-- A weight of the adjoint representation, allowing the zero weight. -/
def Weight (g : Submodule ℂ Mat) (t : Submodule ℝ Mat) (α : Module.Dual ℝ t) : Prop :=
  ∃ X ∈ g, X ≠ 0 ∧ HasWeight t α X

/-- Indecomposable positive weight for the ordering given by `H₀`. -/
def Simple (g : Submodule ℂ Mat) (t : Submodule ℝ Mat) (H₀ : t) (α : Module.Dual ℝ t) : Prop :=
  Weight g t α ∧ 0 < α H₀ ∧
    ∀ β γ, Weight g t β → Weight g t γ → 0 < β H₀ → 0 < γ H₀ → α ≠ β + γ

private abbrev innerCore (s : Submodule ℝ Mat) : InnerProductSpace.Core ℝ s where
  inner := fun X Y => pairing s X Y
  conj_inner_symm X Y := by simpa using pairing_comm Y X
  re_inner_nonneg X := by
    change 0 ≤ pairing s X X
    by_cases h : X = 0
    · simp [h]
    · exact (pairing_pos h).le
  add_left X Y Z := by simp
  smul_left X Y r := by simp
  definite X h := by
    by_contra hn
    exact (pairing_pos hn).ne' h

private lemma joint_top {ι : Type} {s : Submodule ℝ Mat} (T : ι → Module.End ℝ s)
    (hT : ∀ i X Y, pairing s (T i X) Y = pairing s X (T i Y))
    (hC : ∀ i j X, T i (T j X) = T j (T i X)) :
    ⨆ χ : ι → ℝ, ⨅ i, Module.End.eigenspace (T i) (χ i) = ⊤ := by
  let c := innerCore s
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ s)
  apply LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
  · exact hT
  · exact fun i j _ => LinearMap.ext (hC i j)

lemma HasWeight.smul_I {α : Module.Dual ℝ t} {X : Mat} (h : HasWeight t α X) (H : t) :
    (H : Mat) * X - X * (H : Mat) = (Complex.I * (α H : ℂ)) • X := by
  have e := congrArg (Complex.I • ·) (h H)
  rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, undo_herm] at e
  rw [e, mul_smul, Complex.coe_smul]

private lemma linear_weight {χ : t → ℝ} {X : Mat} (hne : X ≠ 0)
    (h : ∀ H : t, herm (H : Mat) * X - X * herm (H : Mat) = χ H • X) :
    ∃ α : Module.Dual ℝ t, HasWeight t α X := by
  refine ⟨{ toFun := χ, map_add' := ?_, map_smul' := ?_ }, h⟩
  · intro H J
    apply smul_left_injective ℝ hne
    change χ (H + J) • X = (χ H + χ J) • X
    rw [add_smul, ← h, ← h, ← h]
    simp only [Submodule.coe_add, herm, smul_add, add_mul, mul_add]
    abel
  · intro r H
    apply smul_left_injective ℝ hne
    change χ (r • H) • X = (r * χ H) • X
    rw [mul_smul, ← h, ← h]
    simp only [Submodule.coe_smul_of_tower, herm, smul_comm (-Complex.I) r,
      smul_mul_assoc, mul_smul_comm, smul_sub]

private def adHerm
    (hg : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g)
    (ht : IsMaximalCommutative (skew g) t) (H : t) : Module.End ℝ (g.restrictScalars ℝ) :=
  (commutatorMap (herm (H : Mat))).restrict (by
    intro X hX
    exact hg _ (g.smul_mem (-Complex.I) (ht.le H.2).1) X hX)

set_option maxHeartbeats 400000 in
/-- A matrix commuting with every nonzero joint eigenvector commutes with the algebra. -/
theorem commute_of_weights
    (hg : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g)
    (ht : IsMaximalCommutative (skew g) t) (Z : Mat)
    (hZ : ∀ α X, X ∈ g → X ≠ 0 → HasWeight t α X → Commute Z X) :
    ∀ X ∈ g, Commute Z X := by
  let s := g.restrictScalars ℝ
  let T : t → Module.End ℝ s := adHerm hg ht
  have hT : ∀ i X Y, pairing s (T i X) Y = pairing s X (T i Y) := by
    intro H X Y
    have e := trace_adjoint (herm (H : Mat)) (X : Mat) (Y : Mat)
    rw [herm_star (ht.le H.2).2] at e
    exact congrArg Complex.re e
  have hC : ∀ i j X, T i (T j X) = T j (T i X) := by
    intro H J X
    have hc : Commute (herm (H : Mat)) (herm (J : Mat)) :=
      ((ht.commute _ H.2 _ J.2).smul_left (-Complex.I)).smul_right (-Complex.I)
    exact Subtype.ext (commutatorMap_commute hc (X : Mat))
  let C := (commutatorMap Z).comp s.subtype
  have hle : (⊤ : Submodule ℝ s) ≤ LinearMap.ker C := by
    rw [← joint_top T hT hC]
    refine iSup_le fun χ X hX => ?_
    rw [LinearMap.mem_ker]
    change Z * (X : Mat) - (X : Mat) * Z = 0
    by_cases h0 : (X : Mat) = 0
    · simp [h0]
    obtain ⟨α, hα⟩ := linear_weight (t := t) (χ := χ) h0 fun H =>
      congrArg (fun W : s => (W : Mat)) (Module.End.mem_eigenspace_iff.mp
        (show X ∈ Module.End.eigenspace (T H) (χ H) from (Submodule.mem_iInf _).mp hX H))
    exact sub_eq_zero.mpr (hZ α X X.2 h0 hα).eq
  intro X hX
  have he : C (⟨X, hX⟩ : s) = 0 := LinearMap.mem_ker.mp (hle (Submodule.mem_top))
  change Z * X - X * Z = 0 at he
  exact sub_eq_zero.mp he

lemma weight_values_finite (g : Submodule ℂ Mat) (t : Submodule ℝ Mat) (H : t) :
    ((fun α : Module.Dual ℝ t => α H) '' {α | Weight g t α}).Finite := by
  apply (Module.End.finite_hasEigenvalue (commutatorMap (herm (H : Mat)))).subset
  rintro _ ⟨α, ⟨X, _, hn, hX⟩, rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := X) ⟨Module.End.mem_eigenspace_iff.mpr (hX H), hn⟩

variable {α β : Module.Dual ℝ t} {H₀ : t} {X Y : Matrix (Fin n) (Fin n) ℂ}

lemma HasWeight.star (ht : IsMaximalCommutative (skew g) t)
    (h : HasWeight t α X) : HasWeight t (-α) Xᴴ := by
  intro H
  have e := congrArg Matrix.conjTranspose (h H)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    herm_star (ht.le H.2).2, Matrix.conjTranspose_smul, star_trivial] at e
  rw [LinearMap.neg_apply, neg_smul, ← e, neg_sub]

lemma Weight.neg (hs : ∀ X ∈ g, Xᴴ ∈ g) (ht : IsMaximalCommutative (skew g) t)
    (h : Weight g t α) : Weight g t (-α) := by
  obtain ⟨X, hX, hn, hw⟩ := h
  exact ⟨_, hs X hX, by simpa using hn, hw.star ht⟩

private lemma derivation (A X Y : Mat) :
    A * (X * Y - Y * X) - (X * Y - Y * X) * A =
      ((A * X - X * A) * Y - Y * (A * X - X * A)) +
      (X * (A * Y - Y * A) - (A * Y - Y * A) * X) := by
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

lemma HasWeight.bracket (hX : HasWeight t α X) (hY : HasWeight t β Y) :
    HasWeight t (α + β) (X * Y - Y * X) := by
  intro H
  rw [derivation, hX H, hY H, LinearMap.add_apply, add_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub]

lemma HasWeight.commute (h : HasWeight t α X) (h0 : α H₀ = 0) : Commute X (H₀ : Mat) := by
  have e := h.smul_I H₀
  rw [h0, Complex.ofReal_zero, mul_zero, zero_smul] at e
  exact (sub_eq_zero.mp e).symm

/-- Regularity on the skew-Hermitian part rules out nonzero weights vanishing at `H₀`. -/
theorem Weight.eq_zero (hs : ∀ X ∈ g, Xᴴ ∈ g) (ht : IsMaximalCommutative (skew g) t)
    (hr : ∀ X ∈ skew g, Commute X (H₀ : Mat) → X ∈ t)
    (hw : Weight g t α) (h0 : α H₀ = 0) : α = 0 := by
  obtain ⟨X, hX, hn, hw⟩ := hw
  have h1 := hw.commute h0
  have h2 := (hw.star ht).commute (H₀ := H₀) (by simp [h0])
  have hsub : X - Xᴴ ∈ t := hr _ ⟨g.sub_mem hX (hs _ hX), by simp⟩ (h1.sub_left h2)
  have hadd : Complex.I • (X + Xᴴ) ∈ t := hr _
    ⟨g.smul_mem _ (g.add_mem hX (hs _ hX)), by simp [add_comm]⟩
    ((h1.add_left h2).smul_left _)
  ext H
  have cp := (ht.commute _ H.2 _ hadd).smul_right (-Complex.I)
  simp only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at cp
  have hc := (cp.add_right (ht.commute _ H.2 _ hsub)).smul_right (2 : ℝ)⁻¹
  rw [add_add_sub_cancel, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at hc
  have he := hw H
  rw [herm, (hc.smul_left (-Complex.I)).eq, sub_self] at he
  exact (smul_eq_zero.mp he.symm).resolve_right hn

lemma Simple.cross_commute (hg : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g)
    (hs : ∀ X ∈ g, Xᴴ ∈ g) (ht : IsMaximalCommutative (skew g) t)
    (hr : ∀ X ∈ skew g, Commute X (H₀ : Mat) → X ∈ t)
    (ha : Simple g t H₀ α) (hb : Simple g t H₀ β) (hne : α ≠ β)
    (hx : X ∈ g) (hy : Y ∈ g) (hX : HasWeight t α X) (hY : HasWeight t β Y) :
    Commute Xᴴ Y := by
  by_contra h
  have hw : Weight g t (-α + β) := ⟨_, hg _ (hs _ hx) _ hy,
    fun e => h (sub_eq_zero.mp e), (hX.star ht).bracket hY⟩
  rcases lt_trichotomy ((-α + β) H₀) 0 with hlt | he | hgt
  · exact ha.2.2 _ _ hb.1 (hw.neg hs ht) hb.2.1 (by simpa using hlt) (by abel)
  · exact hne (neg_add_eq_zero.mp (hw.eq_zero hs ht hr he))
  · exact hb.2.2 _ _ ha.1 hw ha.2.1 hgt (by abel)

/-- The matrix representing a weight up to the squared norm of its eigenvector. -/
def direction (X : Mat) : Mat := Complex.I • (X * Xᴴ - Xᴴ * X)

lemma direction_mem (hg : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g)
    (hs : ∀ X ∈ g, Xᴴ ∈ g) (ht : IsMaximalCommutative (skew g) t)
    (hr : ∀ X ∈ skew g, Commute X (H₀ : Mat) → X ∈ t)
    (hx : X ∈ g) (hX : HasWeight t α X) : direction X ∈ t := by
  apply hr
  · exact ⟨g.smul_mem _ (hg _ hx _ (hs _ hx)), by simp [direction]⟩
  · exact ((hX.bracket (hX.star ht)).commute (H₀ := H₀) (by simp)).smul_left _

private lemma trace_direction (X H : Mat) :
    ((direction X)ᴴ * H).trace = (Xᴴ * (herm H * X - X * herm H)).trace := by
  simp only [direction, herm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_I, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_sub, Matrix.trace_smul, ← mul_assoc]
  rw [Matrix.trace_mul_cycle Xᴴ H X, smul_sub]

lemma direction_apply (hX : HasWeight t α X) (hx : direction X ∈ t) (H : t) :
    pairing t ⟨_, hx⟩ H = (Xᴴ * X).trace.re * α H := by
  change ((direction X)ᴴ * (H : Mat)).trace.re = _
  rw [trace_direction, hX H, mul_smul_comm, Matrix.trace_smul, mul_comm]
  simp

private lemma bracket_cross (hc : Commute Xᴴ Y) :
    (X * Xᴴ - Xᴴ * X) * Y - Y * (X * Xᴴ - Xᴴ * X) =
      -(Xᴴ * (X * Y - Y * X) - (X * Y - Y * X) * Xᴴ) := by
  have e := derivation Xᴴ X Y
  rw [hc.eq, sub_self, mul_zero, zero_mul, sub_self, add_zero] at e
  rw [e, ← neg_sub (Xᴴ * X), neg_mul, mul_neg, neg_sub_neg, neg_sub]

lemma direction_nonpos (hc : Commute Xᴴ Y) :
    ((direction X)ᴴ * direction Y).trace.re ≤ 0 := by
  have h := (Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self (X * Y - Y * X)).trace_nonneg).1
  have e := trace_adjoint X Y (X * Y - Y * X)
  rw [e] at h
  have hs := congrArg Complex.re (Matrix.trace_conjTranspose ((direction X)ᴴ * direction Y))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_re] at hs
  rw [← hs, trace_direction, show herm (direction X) = X * Xᴴ - Xᴴ * X by
    simp [direction, herm, smul_smul], bracket_cross hc, mul_neg, Matrix.trace_neg,
    Complex.neg_re]
  exact neg_nonpos.mpr h

/-- Values of a linearly independent family of functionals can be prescribed arbitrarily. -/
private lemma interpolate {V ι : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {f : ι → Module.Dual ℝ V} (hf : LinearIndependent ℝ f) (a : ι → ℝ) :
    ∃ z : V, ∀ i, f i z = a i := by
  let b := Module.Basis.span hf
  obtain ⟨L, hL⟩ := (b.constr ℝ a).exists_extend
  obtain ⟨z, hz⟩ := (Module.evalEquiv ℝ V).surjective L
  refine ⟨z, fun i => ?_⟩
  change (Module.evalEquiv ℝ V z) (f i) = a i
  rw [hz, ← Module.Basis.coe_span_apply hf i]
  exact (LinearMap.congr_fun hL (b i)).trans (b.constr_basis ℝ a i)

/-- The simple weights can be assigned arbitrary real values on a single matrix in `t`. -/
theorem prescribe (hg : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g)
    (hs : ∀ X ∈ g, Xᴴ ∈ g) (ht : IsMaximalCommutative (skew g) t)
    (hr : ∀ X ∈ skew g, Commute X (H₀ : Mat) → X ∈ t) (a : Module.Dual ℝ t → ℝ) :
    ∃ Z : t, ∀ α, Simple g t H₀ α → α Z = a α := by
  let S := {α : Module.Dual ℝ t // Simple g t H₀ α}
  have h : ∀ i : S, ∃ X ∈ g, X ≠ 0 ∧ HasWeight t i.val X := fun i => i.2.1
  choose x hx hn hw using h
  let v : S → t := fun i => ⟨direction (x i), direction_mem hg hs ht hr (hx i) (hw i)⟩
  let c : S → ℝ := fun i => ((x i)ᴴ * x i).trace.re
  have hp : ∀ i, 0 < c i := by
    intro i
    exact pairing_pos (s := ⊤) (X := ⟨x i, by trivial⟩) (fun h0 => hn i (congrArg Subtype.val h0))
  have hv : LinearIndependent ℝ v := by
    apply (pairing t).linearIndependent_of_pairwise_le_zero
      (fun _ hz => pairing_pos hz) ((pairing t).flip H₀)
    · intro i
      change 0 < pairing t (v i) H₀
      rw [direction_apply (hw i)]
      exact mul_pos (hp i) i.2.2.1
    · intro i j hij
      exact direction_nonpos (i.2.cross_commute hg hs ht hr j.2
        (fun h => hij (Subtype.ext h)) (hx i) (hx j) (hw i) (hw j))
  have hker : (pairing t).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun H hH => ?_
    by_contra h0
    exact (pairing_pos h0).ne' (by rw [hH]; rfl)
  obtain ⟨Z, hZ⟩ := interpolate (hv.map' (pairing t) hker) (fun i => c i * a i.val)
  refine ⟨Z, fun α ha => ?_⟩
  let i : S := ⟨α, ha⟩
  apply mul_left_cancel₀ (hp i).ne'
  exact (direction_apply (hw i) (v i).2 Z).symm.trans (hZ i)

/-- Induct on positive weights by splitting nonsimple weights. Finiteness is needed
only for the set of values at the ordering element. -/
theorem positive_induction (P : Module.Dual ℝ t → Prop)
    (hsimple : ∀ α, Simple g t H₀ α → P α)
    (hadd : ∀ α β, P α → P β → P (α + β))
    (ha : Weight g t α) (hp : 0 < α H₀) : P α := by
  by_contra hn
  let s := {r : ℝ | ∃ β, Weight g t β ∧ 0 < β H₀ ∧ ¬P β ∧ β H₀ = r}
  have hfin : s.Finite := (weight_values_finite g t H₀).subset (by
    rintro _ ⟨β, hw, _, _, rfl⟩
    exact ⟨β, hw, rfl⟩)
  obtain ⟨_, ⟨β, hw, hb, hnβ, rfl⟩, hmin⟩ :=
    Set.exists_min_image s id hfin ⟨_, α, ha, hp, hn, rfl⟩
  have ih : ∀ γ, Weight g t γ → 0 < γ H₀ → γ H₀ < β H₀ → P γ := by
    intro γ hγ hg hlt
    by_contra hc
    exact hlt.not_ge (hmin _ ⟨γ, hγ, hg, hc, rfl⟩)
  refine hnβ (hsimple β ⟨hw, hb, ?_⟩)
  intro γ δ hg hd pg pd e
  have he : β H₀ = γ H₀ + δ H₀ := by rw [e, LinearMap.add_apply]
  exact hnβ (e.symm ▸ hadd γ δ (ih γ hg pg (by linarith)) (ih δ hd pd (by linarith)))

end Langlands.Endoscopy.Data.OutTorusLattice
