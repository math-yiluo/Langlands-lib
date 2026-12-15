import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalCountWeights

/-! # Paired diagonal flows on a single block of a translation tensor -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear LeviTensor TranslationFrame
open scoped TensorProduct Matrix.Norms.Operator _root_.Topology
open Filter
open private realTranslationMatrix_exp_diagonal from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationDiagonal
open private TranslationFrame.curve_eq from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationFrameDerivative
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ} (B : BlockShape N) (i : Fin B.length)
local notation "n" => B.size i
local notation "J" => MonoidHom.mulSingle (f := fun j => Langlands.GeneralLinear (B.size j) ℝ) i
local notation "K" => MonoidHom.mulSingle (f := fun j => Langlands.GeneralLinear (B.size j) ℂ) i

private def countEmbedding := (B.leviEmbedding ℂ).comp K

private theorem complex_single (g : Langlands.GeneralLinear (B.size i) ℝ) :
    complexMatrix (B.leviEmbedding ℝ (Pi.mulSingle i g)) = countEmbedding B i (complexMatrix g) := by
  apply Units.ext
  ext x y
  obtain ⟨⟨p,v⟩,rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨q,w⟩,rfl⟩ := B.indexEquiv.surjective y
  change complexMatrix (B.leviEmbedding ℝ (J g)) (B.index p v) (B.index q w) =
    B.leviEmbedding ℂ (K (complexMatrix g)) (B.index p v) (B.index q w)
  rw [complexMatrix_apply]
  by_cases hpq : p = q
  · subst q
    rw [B.leviEmbedding_apply_same,B.leviEmbedding_apply_same]
    by_cases hp : p = i
    · subst p; simp [MonoidHom.mulSingle,complexMatrix_apply]
    · simp [MonoidHom.mulSingle,Pi.mulSingle_eq_of_ne hp,Matrix.one_apply,apply_ite Complex.ofReal]
  · rw [B.leviEmbedding_apply_ne ℝ _ _ _ hpq,B.leviEmbedding_apply_ne ℂ _ _ _ hpq,Complex.ofReal_zero]

private def countDiagonal (z : Fin (B.size i) → ℂ) (x : Fin N) : ℂ :=
  let a := B.indexEquiv.symm x
  Pi.single (M := fun j => Fin (B.size j) → ℂ) i z a.1 a.2

private theorem countDiagonal_index (z : Fin (B.size i) → ℂ) (p : Fin B.length) (v : Fin (B.size p)) :
    countDiagonal B i z (B.index p v) = Pi.single (M := fun j => Fin (B.size j) → ℂ) i z p v := by
  change countDiagonal B i z (B.indexEquiv ⟨p,v⟩) = _
  exact congrArg (fun a : (Σ j, Fin (B.size j)) => Pi.single (M := fun j => Fin (B.size j) → ℂ) i z a.1 a.2) (B.indexEquiv.symm_apply_apply ⟨p,v⟩)

private theorem countEmbedding_flow (z : Fin (B.size i) → ℂ) (t : ℝ) :
    countEmbedding B i (translationDiagonalFlow z t) = translationDiagonalFlow (countDiagonal B i z) t := by
  apply Units.ext
  ext x y
  obtain ⟨⟨p,v⟩,rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨q,w⟩,rfl⟩ := B.indexEquiv.surjective y
  change B.leviEmbedding ℂ (K (translationDiagonalFlow z t)) (B.index p v) (B.index q w) =
    Matrix.diagonal (fun j => Complex.exp ((t : ℂ) * countDiagonal B i z j)) (B.index p v) (B.index q w)
  by_cases hpq : p = q
  · subst q
    rw [B.leviEmbedding_apply_same,Matrix.diagonal_apply,countDiagonal_index]
    simp only [(B.index p).injective.eq_iff]
    by_cases hp : p = i
    · subst p
      simp [MonoidHom.mulSingle]
      change Matrix.diagonal (fun j => Complex.exp ((t : ℂ) * z j)) v w = _
      rw [Matrix.diagonal_apply]
    · simp [MonoidHom.mulSingle,Pi.mulSingle_eq_of_ne hp,Pi.single_eq_of_ne hp,Matrix.one_apply]
  · have hne : B.index p v ≠ B.index q w := fun h => hpq (by
      simpa only [coordinateBlock_index] using congrArg B.coordinateBlock h)
    rw [B.leviEmbedding_apply_ne ℂ _ _ _ hpq, Matrix.diagonal_apply_ne _ hne]

variable (u : TranslationFrame N) (d m : ℕ)

private theorem countDiagonal_sum (x : TranslationTensorIndex N d m) (z : Fin (B.size i) → ℂ) :
    (∑ k, (translationIndexWeight x k : ℂ) * countDiagonal B i z k) =
      ∑ j, (translationIndexWeight x (B.index i j) : ℂ) * z j := by
  rw [← Equiv.sum_comp B.indexEquiv,Fintype.sum_sigma,Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun v _ => ?_
    change (translationIndexWeight x (B.index i v) : ℂ) * countDiagonal B i z (B.index i v) = _
    rw [countDiagonal_index,Pi.single_eq_same]
  · intro p _ hp
    refine Finset.sum_eq_zero fun v _ => ?_
    change (translationIndexWeight x (B.index p v) : ℂ) * countDiagonal B i z (B.index p v) = _
    rw [countDiagonal_index,Pi.single_eq_of_ne hp,Pi.zero_apply,mul_zero]
  · simp

variable (σ : Equiv.Perm (Fin (B.size i))) (hσ : Function.Involutive σ)
local notation "A" => blockPairedBasisUnit σ hσ
local notation "T" => translationTensorRep N d m
local notation "R" => glReal (B.size i)

/-- The ambient basis vector after changing the chosen block to paired coordinates. -/
def realDiagonalPairedVector (x : TranslationTensorIndex N d m) :=
  u.chart d m (T (countEmbedding B i A) (translationTensorBasis N d m x))

/-- Along a real direction diagonal in paired coordinates on one block, the
corresponding tensor vector transforms by the exponential of the restricted weight. -/
def RealDiagonalCountFlowStatement : Prop :=
  ∀ (X : (R).lieAlgebra) (z : Fin (B.size i) → ℂ),
  glRealPairedLieMatrix σ hσ ((1 : ℂ) ⊗ₜ[ℝ] X) = Matrix.diagonal z →
  ∀ (x : TranslationTensorIndex N d m) (t : ℝ),
    u.action d m (expCurve ℝ (blockLieEmbedding B i X.val) t) (realDiagonalPairedVector B i u d m σ hσ x) =
    Complex.exp ((t : ℂ) * ∑ j, (translationIndexWeight x (B.index i j) : ℂ) * z j) •
      realDiagonalPairedVector B i u d m σ hσ x

theorem realDiagonalCountFlow : RealDiagonalCountFlowStatement B i u d m σ hσ := by
  intro X z hX x t
  have hg : complexMatrix (expCurve ℝ X.val t) * A = A * translationDiagonalFlow z t := by
    rw [TranslationFrame.curve_eq, ← realTranslationMatrix_exp_diagonal σ hσ X z hX]
    change complexMatrix _ * A = A * (A⁻¹ * complexMatrix ((R).exp (t • X)) * A)
    rw [← mul_assoc, mul_inv_cancel_left]
  rw [realDiagonalPairedVector,expCurve_blockLieEmbedding,action_chart,complex_single]
  let v := translationTensorBasis N d m x
  let f := countEmbedding B i
  change u.chart d m ((T (f (complexMatrix (expCurve ℝ X.val t))) * T (f A)) v) = _
  rw [← map_mul, ← map_mul,hg,map_mul,map_mul]
  change u.chart d m (T (f A) (T (countEmbedding B i (translationDiagonalFlow z t)) v)) = _
  rw [countEmbedding_flow]
  unfold v
  rw [realSegmentTranslationTensor,map_smul,map_smul,← countDiagonal_sum B i d m x z]
  rfl

local notation "V" => realDiagonalPairedVector B i u d m σ hσ
local notation "E" => glRealPairedLieMatrix σ hσ
local notation "ρ" => HarishChandraPair.ModuleRep.lieAction (u.pair d m)

private theorem count_real_diagonal (x : TranslationTensorIndex N d m) (z : Fin (B.size i) → ℂ)
    (hz : ∀ j, star (z (σ j)) = z j) :
    ρ (realDiagonalAmbientDirection B i (translationDiagonalLie σ hσ z)) (V x) =
      (∑ j, (translationIndexWeight x (B.index i j) : ℂ) * z j) • V x := by
  have hReal : IsRealUnderBlockReversal σ (Matrix.diagonal z) := by
    intro a b
    by_cases h : a = b
    · subst b; simpa only [Matrix.diagonal_apply_eq] using hz a
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (σ.injective.ne h)]
  obtain ⟨Y, hY⟩ := (blockPairedRealCoordinates (Fin n) σ hσ _).mp hReal
  let X : (R).lieAlgebra := ⟨Y, by rw [(generalLinearStructure _).1.2.2.2]; exact LieSubalgebra.mem_top Y⟩
  have hX : E ((1 : ℂ) ⊗ₜ[ℝ] X) = Matrix.diagonal z := by
    rw [glRealPairedLieMatrix_tmul,one_smul]; exact hY
  have he : translationDiagonalLie σ hσ z = realBlockDirection X.val := (E).injective (by
    change E ((E).symm (Matrix.diagonal z)) = E ((1 : ℂ) ⊗ₜ[ℝ] X)
    rw [LieEquiv.apply_symm_apply,hX])
  rw [he,realDiagonalAmbientDirection_real]
  let w := ∑ j, (translationIndexWeight x (B.index i j) : ℂ) * z j
  have hs : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w)) w 0 := by
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using
      ((hasDerivAt_mul_const (x := (0 : ℂ)) w).cexp.comp_ofReal (z := (0 : ℝ)))
  have h := u.slope d m (blockLieEmbedding B i X.val) (V x)
  simp only [realDiagonalCountFlow B i u d m σ hσ X z hX x] at h
  apply tendsto_nhds_unique h
  simpa only [zero_add,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,Complex.coe_smul] using
    (hs.smul_const (V x)).tendsto_slope_zero

/-- The complexified action of the single-block diagonal on the paired vectors. -/
def RealDiagonalCountActionStatement : Prop :=
  ∀ (x : TranslationTensorIndex N d m) (z : Fin (B.size i) → ℂ),
    ρ (realDiagonalAmbientDirection B i (translationDiagonalLie σ hσ z)) (V x) =
      (∑ j, (translationIndexWeight x (B.index i j) : ℂ) * z j) • V x

theorem realDiagonalCountAction : RealDiagonalCountActionStatement B i u d m σ hσ := by
  intro v z
  let zc : Fin n → ℂ := fun j => star (z (σ j))
  let x : Fin n → ℂ := fun j => (z j + zc j) / 2
  let y : Fin n → ℂ := fun j => -Complex.I * ((z j - zc j) / 2)
  have hx (j : Fin n) : star (x (σ j)) = x j := by
    simp [x, zc, hσ j, add_comm]
  have hy (j : Fin n) : star (y (σ j)) = y j := by
    simp only [y, zc, star_mul, star_neg, Complex.star_def, map_div₀, map_sub, map_ofNat,
      Complex.conj_conj, hσ j, Complex.conj_I, neg_neg]
    ring
  have hz : z = x + Complex.I • y := by
    ext j
    change z j = (z j + zc j) / 2 + Complex.I * (-Complex.I * ((z j - zc j) / 2))
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    ring
  rw [hz]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    count_real_diagonal B i u d m σ hσ v x hx, count_real_diagonal B i u d m σ hσ v y hy,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,add_smul,smul_smul]
  rw [Finset.mul_sum]
  simp only [mul_left_comm Complex.I]

#check RealDiagonalCountFlowStatement
#check RealDiagonalCountActionStatement
#check realDiagonalPairedVector
end Langlands.NormalizedIntertwining.Archimedean
