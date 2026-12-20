import Langlands.Endoscopy.Weighted.SemisimpleCharacter
import Langlands.Endoscopy.Weighted.TorusExponentialProof
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.Endoscopy.Weighted.ExponentialNaturality
import Langlands.GroupScheme.Chevalley.ActualRepresentationExtension
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Mathlib.Analysis.Matrix.Normed

/-! # Topologically nilpotent powers and the Lie Jordan decomposition -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.Lie Langlands.LinearAlgebra

universe u

section Matrices

variable {K : Type u} [Field K] {m n r : ℕ}

private lemma intertwines_pow {C : Matrix (Fin m) (Fin r) K}
    {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin r) (Fin r) K}
    (hC : C * B = A * C) (l : ℕ) : C * B ^ l = A ^ l * C := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, pow_succ A, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hC,
      Matrix.mul_assoc]

variable [TopologicalSpace K] [IsTopologicalRing K]

private lemma tendsto_subquotient
    {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin r) (Fin r) K}
    {Z : Matrix (Fin n) (Fin n) K}
    {C : Matrix (Fin m) (Fin r) K} {D : Matrix (Fin n) (Fin r) K}
    (hC : C * B = A * C) (hCi : Function.Injective C.mulVecLin)
    (hD : D * B = Z * D) (hDs : Function.Surjective D.mulVecLin)
    (hA : Tendsto (fun l : ℕ => A ^ l) atTop (𝓝 0)) :
    Tendsto (fun l : ℕ => Z ^ l) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := C.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hCi)
  obtain ⟨R, hR⟩ := D.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hDs)
  have hLC : LinearMap.toMatrix' L * C = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hL
  have hDR : D * LinearMap.toMatrix' R = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hR
  have hcont : Continuous (fun M : Matrix (Fin m) (Fin m) K =>
      D * (LinearMap.toMatrix' L * (M * C)) * LinearMap.toMatrix' R) :=
    (continuous_const.matrix_mul (continuous_const.matrix_mul
      (continuous_id.matrix_mul continuous_const))).matrix_mul continuous_const
  have h := (hcont.tendsto 0).comp hA
  simp only [Function.comp_def, Matrix.zero_mul, Matrix.mul_zero] at h
  apply h.congr'
  filter_upwards with l
  rw [← intertwines_pow hC, ← Matrix.mul_assoc (LinearMap.toMatrix' L), hLC,
    Matrix.one_mul, intertwines_pow hD, Matrix.mul_assoc, hDR, Matrix.mul_one]

end Matrices

section Nilpotent

open scoped Matrix.Norms.Elementwise

variable {K : Type u} [NormedField K] [IsUltrametricDist K] {n : ℕ}

private lemma tendsto_nsmul_zero (K : Type u) [NormedField K] [IsUltrametricDist K]
    {V : Type u} [NormedAddCommGroup V] [NormedSpace K V]
    {v : ℕ → V} (hv : Tendsto v atTop (𝓝 0)) (b : ℕ → ℕ) :
    Tendsto (fun l => b l • v l) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hv ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) hv
  rw [← Nat.cast_smul_eq_nsmul K, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)

private lemma tendsto_add_nilpotent {N A : Matrix (Fin n) (Fin n) K}
    (hn : IsNilpotent N) (hc : Commute N A)
    (ha : Tendsto (fun l : ℕ => A ^ l) atTop (𝓝 0)) :
    Tendsto (fun l : ℕ => (N + A) ^ l) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := hn
  let term := fun (l k : ℕ) => N ^ k * A ^ (l - k) * (l.choose k : Matrix (Fin n) (Fin n) K)
  have ht (k : ℕ) : Tendsto (fun l => term l k) atTop (𝓝 0) := by
    have h : Tendsto (fun l => N ^ k * A ^ (l - k)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (ha.comp (tendsto_sub_atTop_nat k)).const_mul (N ^ k)
    apply (tendsto_nsmul_zero K h (fun l => l.choose k)).congr'
    filter_upwards with l
    dsimp only [term]
    rw [nsmul_eq_mul, Nat.cast_comm]
  have hs : Tendsto (fun l => ∑ k ∈ Finset.range m, term l k) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range m) (fun k _ => ht k)
  apply hs.congr'
  filter_upwards [eventually_ge_atTop m] with l hl
  rw [hc.add_pow]
  refine Finset.sum_subset (Finset.range_mono (Nat.le_succ_of_le hl)) ?_
  intro k _ hk
  have hk' := Nat.le_of_not_gt (mt Finset.mem_range.mpr hk)
  simp [term, pow_eq_zero_of_le hk' hm]

private lemma tendsto_jordan_iff [PerfectField K] {A B : Matrix (Fin n) (Fin n) K}
    (hb : Matrix.toLin' B = jordanSemisimplePart (Matrix.toLin' A)) :
    Tendsto (fun l : ℕ => A ^ l) atTop (𝓝 0) ↔
      Tendsto (fun l : ℕ => B ^ l) atTop (𝓝 0) := by
  obtain ⟨_, hn, _, hc⟩ := jordanSemisimplePart_properties (Matrix.toLin' A)
  unfold jordanNilpotentPart at hn hc
  rw [← hb] at hn hc
  have hn' := hn.map LinearMap.toMatrixAlgEquiv'
  have hc' := hc.map LinearMap.toMatrixAlgEquiv'
  have hround (M : Matrix (Fin n) (Fin n) K) :
      LinearMap.toMatrixAlgEquiv' (Matrix.toLin' M) = M :=
    LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' M
  simp only [map_sub, hround] at hn' hc'
  constructor
  · intro ha
    have ha' : Commute (A - B) A := by
      simpa only [sub_add_cancel] using (Commute.refl (A - B)).add_right hc'
    simpa only [neg_sub, sub_add_cancel] using tendsto_add_nilpotent hn'.neg ha'.neg_left ha
  · intro h
    simpa only [sub_add_cancel] using tendsto_add_nilpotent hn' hc' h

end Nilpotent

section Lie

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

omit [CharZero F] in
/-- Restriction to a closed subgroup detects power convergence. -/
theorem isTopNilpotent_iff_of_closed
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (i : H ⟶ G) (hi : IsClosedSubgroup i) (Z : Additive (lieKernel H F)) :
    IsTopNilpotent H Z ↔ IsTopNilpotent G (Lie.targetMapLinear i F Z) := by
  constructor
  · intro hZ n ρ
    change Tendsto (fun l : ℕ => (ρ.tangentMatrix F (Lie.targetMap i F Z.toMul)) ^ l)
      atTop (𝓝 0)
    rw [← ρ.tangentMatrix_restrict]
    exact hZ n (ρ.restrict i)
  · intro hZ n σ
    obtain ⟨m, ρ, r, τ, C, D, hC, hCi, hD, hDs⟩ :=
      Chevalley.hasAmbientSubquotients_of_isClosedSubgroup i hi n σ
    refine tendsto_subquotient (hC.tangentMatrix Z.toMul) hCi
      (hD.tangentMatrix Z.toMul) hDs ?_
    rw [ρ.tangentMatrix_restrict]
    exact hZ m ρ

/-- The nilpotent summand does not affect the power test. -/
theorem isTopNilpotent_iff_semisimple (X : Additive (lieKernel G F)) :
    IsTopNilpotent G X ↔ IsTopNilpotent G (Additive.ofMul (semisimpleKernel G X.toMul)) := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  unfold IsTopNilpotent
  exact forall_congr' fun _ => forall_congr' fun ρ =>
    tendsto_jordan_iff (ρ.tangentMatrix_semisimpleKernel X.toMul)

end Lie

/-- Passage to the semisimple part reduces the character criterion and
exponential radius estimate to the corresponding torus statements. -/
theorem semisimpleCharacterOfTorus (ht : TorusExponentialStatement.{u})
    (hn : ExponentialNaturalityStatement.{u}) : SemisimpleCharacterStatement.{u} := by
  intro F _ _ _ _ _ G _
  refine ⟨fun _ _ i hi Z => isTopNilpotent_iff_of_closed i hi Z, ?_⟩
  intro X S
  have hs := isTopNilpotent_iff_semisimple X
  refine ⟨hs, ?_, ?_⟩
  · intro hsm
    have hS := isSemisimpleElement_semisimpleKernel G X.toMul
    obtain ⟨T, i, hi, h⟩ := exists_isMaximalTorus_forall_tangent_of_pairwise
      1 G [S.toMul] rfl (by simpa [S] using hS) (by simp)
    exact ⟨T, i, hi, h S.toMul (by simp)⟩
  · intro hft hb T _ i hi Z hZ E _ _ _ _ _ _ hE hT
    have hbT := ((hn F G).1 T.toGrp i).2.2 hft hi hb
    have he := ht F E hE T hT hbT
    have hiff : IsTopNilpotent G X ↔ IsTopNilpotent T.toGrp Z := by
      rw [isTopNilpotent_iff_of_closed i hi, hZ]
      exact hs
    exact ⟨hiff.trans (he.2.1 Z), fun hx => he.2.2.2.1 Z (hiff.mp hx)⟩

/-- Topological nilpotence tested by characters on the semisimple part. -/
theorem semisimpleCharacter : SemisimpleCharacterStatement.{u} :=
  semisimpleCharacterOfTorus torusExponential exponentialNaturality

end Langlands.Endoscopy.Weighted
