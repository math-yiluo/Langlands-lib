import Langlands.BaseChange.ArchimedeanRadicalDiscriminant
import Langlands.Group.GL.BlockUnipotentHaarProof

/-! # The archimedean Levi action on radical Haar measure -/


noncomputable section

open MeasureTheory MeasureTheory.Measure Matrix
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.BaseChange.TwistedLocalDescent

universe u

set_option autoImplicit false

section Linear

variable {F : Type u} [Field F]

private def rectangularRight {a b : ℕ} (A : Matrix (Fin b) (Fin b) F) :
    Module.End F (Matrix (Fin a) (Fin b) F) where
  toFun X := X * A
  map_add' X Y := Matrix.add_mul X Y A
  map_smul' c X := Matrix.smul_mul c X A

private theorem det_rectangularRight {a b : ℕ} (A : Matrix (Fin b) (Fin b) F) :
    (rectangularRight (a := a) A).det = A.det ^ a := by
  let L := Matrix.toLin' Aᵀ
  let e : (Fin a → Fin b → F) ≃ₗ[F] Matrix (Fin a) (Fin b) F := Matrix.ofLinearEquiv F
  have heq : rectangularRight (a := a) A =
      e.toLinearMap ∘ₗ LinearMap.pi (fun i : Fin a => L.comp (LinearMap.proj i)) ∘ₗ
        e.symm.toLinearMap := by
    ext1 X
    ext i j
    change (X * A) i j = (Aᵀ *ᵥ X i) j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [heq, LinearMap.det_conj, LinearMap.det_pi]
  simp [L]

private def rectangularLeft {a b : ℕ} (A : Matrix (Fin a) (Fin a) F) :
    Module.End F (Matrix (Fin a) (Fin b) F) where
  toFun X := A * X
  map_add' X Y := Matrix.mul_add A X Y
  map_smul' c X := Matrix.mul_smul A c X

private theorem det_rectangularLeft {a b : ℕ} (A : Matrix (Fin a) (Fin a) F) :
    (rectangularLeft (b := b) A).det = A.det ^ b := by
  let e := Matrix.transposeLinearEquiv (Fin b) (Fin a) F F
  have heq : rectangularLeft (b := b) A =
      e.toLinearMap ∘ₗ rectangularRight (a := b) Aᵀ ∘ₗ e.symm.toLinearMap := by
    ext1 X
    change A * X = (Xᵀ * Aᵀ)ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [heq, LinearMap.det_conj, det_rectangularRight, Matrix.det_transpose]

private theorem det_piMap_fin (n : ℕ) (M : Fin n → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)] [∀ i, FiniteDimensional F (M i)]
    (f : ∀ i, Module.End F (M i)) : (LinearMap.piMap f).det = ∏ i, (f i).det := by
  classical
  induction n with
  | zero =>
      have : Subsingleton (∀ i : Fin 0, M i) := ⟨fun _ _ => funext (fun i => i.elim0)⟩
      rw [LinearMap.det_eq_one_of_subsingleton, Fin.prod_univ_zero]
  | succ n ih =>
      let e : (∀ i, M i) ≃ₗ[F] M 0 × (∀ i : Fin n, M i.succ) :=
        { (Fin.consEquiv M).symm with
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hconj : e.conj (LinearMap.piMap f) =
          (f 0).prodMap (LinearMap.piMap fun i : Fin n => f i.succ) := by
        apply LinearMap.ext
        intro x
        apply Prod.ext
        · change f 0 (Fin.cons x.1 x.2 0) = f 0 x.1
          rw [Fin.cons_zero]
        · funext i
          change f i.succ (Fin.cons x.1 x.2 i.succ) = f i.succ (x.2 i)
          rw [Fin.cons_succ]
      calc
        (LinearMap.piMap f).det = (e.conj (LinearMap.piMap f)).det :=
          (LinearMap.det_conj (LinearMap.piMap f) e).symm
        _ = ∏ i, (f i).det := by rw [hconj, LinearMap.det_prodMap, ih, Fin.prod_univ_succ]

private theorem det_piMap_fintype {I : Type} [Fintype I] (M : I → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)] [∀ i, FiniteDimensional F (M i)]
    (f : ∀ i, Module.End F (M i)) : (LinearMap.piMap f).det = ∏ i, (f i).det := by
  classical
  let e := Fintype.equivFin I
  let E := LinearEquiv.piCongrLeft' F M e
  let f' (i : Fin (Fintype.card I)) : Module.End F (M (e.symm i)) := f (e.symm i)
  have hconj : E.conj (LinearMap.piMap f) = LinearMap.piMap f' := by
    apply LinearMap.ext
    intro x
    funext j
    simp [E, f', LinearEquiv.piCongrLeft'_apply, LinearEquiv.conj_apply_apply]
  calc
    (LinearMap.piMap f).det = (E.conj (LinearMap.piMap f)).det :=
      (LinearMap.det_conj (LinearMap.piMap f) E).symm
    _ = ∏ i, (f' i).det := by rw [hconj, det_piMap_fin]
    _ = ∏ i, (f i).det :=
      Fintype.prod_equiv e.symm (fun i => (f' i).det) (fun i => (f i).det) (fun _ => rfl)

variable {n : ℕ} (B : BlockShape n)

private def upperLeviActionLinear (m : B.Levi F) : Module.End F (B.RadicalCoordinates F) :=
  LinearMap.piMap fun ij =>
    (rectangularRight ((m ij.1.2)⁻¹).val).comp (rectangularLeft (m ij.1.1).val)

private theorem upperLeviActionLinear_apply (m : B.Levi F) (X : B.RadicalCoordinates F)
    (ij : B.UpperPair) :
    upperLeviActionLinear B m X ij = (m ij.1.1).val * X ij * ((m ij.1.2)⁻¹).val := rfl

private theorem upperLeviActionLinear_mul (a b : B.Levi F) :
    upperLeviActionLinear B (a * b) = (upperLeviActionLinear B a).comp (upperLeviActionLinear B b) := by
  apply LinearMap.ext
  intro X
  funext ij
  simp only [LinearMap.comp_apply, upperLeviActionLinear_apply, Pi.mul_apply, _root_.mul_inv_rev,
    Units.val_mul, Matrix.mul_assoc]

private theorem det_upperLeviActionLinear (m : B.Levi F) :
    (upperLeviActionLinear B m).det = (lowerAdjoint B m).det⁻¹ := by
  classical
  have hUpper : (upperLeviActionLinear B m).det = ∏ ij : B.UpperPair,
      ((rectangularRight (a := B.size ij.1.1) ((m ij.1.2)⁻¹).val).comp
        (rectangularLeft (m ij.1.1).val)).det :=
    det_piMap_fintype _ (fun ij : B.UpperPair => (rectangularRight ((m ij.1.2)⁻¹).val).comp
      (rectangularLeft (m ij.1.1).val))
  rw [hUpper, det_lowerAdjoint, ← Finset.prod_inv_distrib]
  simp only [LinearMap.det_comp, det_rectangularRight, det_rectangularLeft]
  let P := {ij : Fin B.length × Fin B.length // ij.2 < ij.1}
  let e : B.UpperPair ≃ P :=
    ⟨fun ij => ⟨ij.1.swap, ij.2⟩, fun ij => ⟨ij.1.swap, ij.2⟩,
      fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  let f (ij : Fin B.length × Fin B.length) : F :=
    ((m ij.1).val.det ^ B.size ij.2 * ((m ij.2)⁻¹).val.det ^ B.size ij.1)⁻¹
  have hf : ∏ ij ∈ Finset.univ.filter (fun ij : Fin B.length × Fin B.length => ij.2 < ij.1),
      f ij = ∏ ij : P, f ij.val := Finset.prod_subtype _ (by simp) _
  rw [hf]
  apply Fintype.prod_equiv e
  intro ij
  change ((m ij.1.2)⁻¹).val.det ^ B.size ij.1.1 * (m ij.1.1).val.det ^ B.size ij.1.2 =
    ((m ij.1.2).val.det ^ B.size ij.1.1 * ((m ij.1.1)⁻¹).val.det ^ B.size ij.1.2)⁻¹
  have det_inv {k : ℕ} (g : GeneralLinear k F) : (g⁻¹).val.det = g.val.det⁻¹ := by
    change (GeneralLinear.determinant (g⁻¹)).val = (GeneralLinear.determinant g).val⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val]
  simp only [det_inv, inv_pow, _root_.mul_inv_rev, inv_inv]
  exact mul_comm _ _

end Linear

section Haar

variable {F : Type u} [NormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} (B : BlockShape n)

local notation "U" => B.unipotentRadical F
local notation "V" => B.RadicalCoordinates F
local notation "M" => B.Levi F

private theorem square_archimedeanLeviHalfModulus (m : M) :
    archimedeanLeviHalfModulus B m ^ 2 = |Algebra.norm ℝ (upperLeviActionLinear B m).det| := by
  rw [det_upperLeviActionLinear, archimedeanLeviHalfModulus, Real.sq_sqrt (inv_nonneg.mpr (abs_nonneg _)),
    Algebra.norm_inv, abs_inv]

/-- The positive half-modulus in archimedean orbital descent is multiplicative. -/
theorem archimedeanLeviHalfModulus_mul (a b : M) :
    archimedeanLeviHalfModulus B (a * b) =
      archimedeanLeviHalfModulus B a * archimedeanLeviHalfModulus B b := by
  have h := archimedeanLeviHalfModulus_pos B (a * b)
  have ha := archimedeanLeviHalfModulus_pos B a
  have hb := archimedeanLeviHalfModulus_pos B b
  have hsq : archimedeanLeviHalfModulus B (a * b) ^ 2 =
      (archimedeanLeviHalfModulus B a * archimedeanLeviHalfModulus B b) ^ 2 := by
    rw [mul_pow, square_archimedeanLeviHalfModulus, square_archimedeanLeviHalfModulus,
      square_archimedeanLeviHalfModulus, upperLeviActionLinear_mul, LinearMap.det_comp,
      map_mul, abs_mul]
  nlinarith only [h, mul_pos ha hb, hsq, sq_nonneg (archimedeanLeviHalfModulus B (a * b) -
    archimedeanLeviHalfModulus B a * archimedeanLeviHalfModulus B b)]

variable [MeasurableSpace F] [MeasurableSpace (B.unipotentRadical F)]

/-- On the unipotent radical over a finite-dimensional real normed field,
pushing left Haar measure forward by a Levi element multiplies it by the
reciprocal of the parabolic modulus. -/
def ArchimedeanLeviRadicalScalingStatement [SecondCountableTopology F]
    [BorelSpace F] [BorelSpace U] : Prop :=
  have := ‹FiniteDimensional ℝ F›;
  ∀ (m : M) (ν : Measure U) [ν.IsHaarMeasure],
    ν.map (B.leviAction F m) = ENNReal.ofReal ((archimedeanLeviHalfModulus B m ^ 2)⁻¹) • ν

variable [SecondCountableTopology F] [BorelSpace F] [BorelSpace (B.unipotentRadical F)]

set_option maxHeartbeats 2400000 in
theorem archimedeanLeviRadicalScaling : ArchimedeanLeviRadicalScalingStatement (F := F) B := by
  intro m ν _
  let Block (ij : B.UpperPair) := Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) F
  let : ∀ ij : B.UpperPair, SecondCountableTopology (Block ij) := fun ij =>
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let : ∀ ij : B.UpperPair, LocallyCompactSpace (Block ij) := fun ij =>
    inferInstanceAs (LocallyCompactSpace (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let μ : ∀ ij : B.UpperPair, Measure (Block ij) := fun _ => addHaar
  let : ∀ ij, (μ ij).IsAddHaarMeasure := fun _ => inferInstance
  let : ∀ ij, SigmaFinite (μ ij) := fun _ => inferInstance
  let bV : BorelSpace V := Pi.borelSpace
  let e := B.radicalCoordinatesHomeomorph F
  let ρ := (Measure.pi μ).map e.symm
  let : ρ.IsHaarMeasure := B.coordinateHaar_of_triangular F
    Langlands.HarmonicAnalysis.finiteTriangularTranslation μ
  let : LocallyCompactSpace U := e.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology U := e.secondCountableTopology
  let D := (upperLeviActionLinear B m).restrictScalars ℝ
  have hD : D.det ≠ 0 := by
    rw [show D.det = Algebra.norm ℝ (upperLeviActionLinear B m).det from LinearMap.det_restrictScalars]
    intro h
    have hs := square_archimedeanLeviHalfModulus B m
    rw [h, abs_zero] at hs
    exact (pow_ne_zero _ (archimedeanLeviHalfModulus_pos B m).ne') hs
  have hscale : |D.det⁻¹| = (archimedeanLeviHalfModulus B m ^ 2)⁻¹ := by
    rw [abs_inv, show D.det = Algebra.norm ℝ (upperLeviActionLinear B m).det from
      LinearMap.det_restrictScalars, square_archimedeanLeviHalfModulus]
  have hmap : (Measure.pi μ).map D =
      ENNReal.ofReal ((archimedeanLeviHalfModulus B m ^ 2)⁻¹) • Measure.pi μ := by
    rw [← hscale]
    exact @Measure.map_linearMap_addHaar_eq_smul_addHaar V _ _ _ bV _ (Measure.pi μ)
      (Measure.pi.isAddHaarMeasure μ) D hD
  have ha : Measurable (B.leviAction F m) :=
    ((B.continuous_leviAction F).comp (continuous_const.prodMk continuous_id)).measurable
  have heq : B.leviAction F m ∘ e.symm = e.symm ∘ D := by
    funext X
    apply e.injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    funext ij
    exact B.radicalCoordinates_leviAction_symm F m X ij
  have hρ : ρ.map (B.leviAction F m) =
      ENNReal.ofReal ((archimedeanLeviHalfModulus B m ^ 2)⁻¹) • ρ := by
    change ((Measure.pi μ).map e.symm).map _ = _
    rw [Measure.map_map ha e.symm.measurable, heq,
      ← Measure.map_map e.symm.measurable D.continuous_of_finiteDimensional.measurable,
      hmap, Measure.map_smul _ e.symm.measurable.aemeasurable]
  rw [isMulLeftInvariant_eq_smul ν ρ, Measure.map_smul _ ha.aemeasurable, hρ]
  rw [smul_comm]

end Haar

end Langlands.BaseChange
