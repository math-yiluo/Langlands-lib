import Langlands.Endoscopy.Real.TemperedParameter.Family
import Langlands.Endoscopy.Real.TemperedParameter.WeilLift
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity

/-! # Monomial bounded parameters of symplectic and odd orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Weil.Archimedean Parameter _root_.Matrix
open scoped _root_.Matrix

namespace Monomial

variable {N : ℕ}

/-- Diagonal invertible matrices. -/
def diag : (Fin N → ℂˣ) →* ComplexGL N :=
  let w : (Fin N → ℂˣ) →* (Fin N → ℂ) :=
    { toFun := fun t i => (t i).val
      map_one' := by ext; simp
      map_mul' := by intro s t; ext; simp }
  ((Matrix.diagonalRingHom (Fin N) ℂ).toMonoidHom.comp w).toHomUnits

theorem diag_val (t : Fin N → ℂˣ) : (diag t).val = diagonal (fun i => (t i : ℂ)) := rfl

/-- The monomial matrix `e_k ↦ d_k e_{σ k}`. -/
def mono (σ : Equiv.Perm (Fin N)) (d : Fin N → ℂˣ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i k => if i = σ k then (d k : ℂ) else 0

theorem mono_mul (σ τ : Equiv.Perm (Fin N)) (d e : Fin N → ℂˣ) :
    mono σ d * mono τ e = mono (σ * τ) (fun k => d (τ k) * e k) := by
  ext i k
  simp only [mono, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply, Units.val_mul]
  rw [Finset.sum_eq_single (τ k)]
  · by_cases h : i = σ (τ k) <;> simp [h]
  · intro l _ hl
    simp [hl]
  · simp

theorem mono_one (e : Fin N → ℂˣ) : mono 1 e = diagonal (fun k => (e k : ℂ)) := by
  ext i k
  by_cases h : i = k
  · subst h; simp [mono]
  · simp [mono, h]

/-- The invertible monomial matrix. -/
def monoGL (σ : Equiv.Perm (Fin N)) (d : Fin N → ℂˣ) : ComplexGL N where
  val := mono σ d
  inv := mono σ⁻¹ (fun k => (d (σ⁻¹ k))⁻¹)
  val_inv := by
    rw [mono_mul, mul_inv_cancel, mono_one]
    ext i k
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  inv_val := by
    rw [mono_mul, inv_mul_cancel, mono_one]
    ext i k
    simp [Matrix.diagonal_apply, Matrix.one_apply]

theorem monoGL_mul_diag (σ : Equiv.Perm (Fin N)) (d t t' : Fin N → ℂˣ)
    (h : ∀ k, t' (σ k) = t k) : monoGL σ d * diag t = diag t' * monoGL σ d := by
  apply Units.ext
  ext i k
  simp only [Units.val_mul, diag_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (if i = σ k then (d k : ℂ) else 0) * t k = t' i * (if i = σ k then (d k : ℂ) else 0)
  by_cases hi : i = σ k
  · subst hi; rw [h, ite_eq_left rfl, mul_comm]
  · simp [hi]

theorem monoGL_sq (σ : Equiv.Perm (Fin N)) (d : Fin N → ℂˣ) (hσ : ∀ k, σ (σ k) = k) :
    monoGL σ d * monoGL σ d = diag (fun k => d (σ k) * d k) := by
  apply Units.ext
  change mono σ d * mono σ d = _
  rw [mono_mul, show σ * σ = 1 from Equiv.ext hσ, mono_one, diag_val]

theorem mono_transpose_mul_mul (σ : Equiv.Perm (Fin N)) (d : Fin N → ℂˣ)
    (J : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    ((mono σ d)ᵀ * J * mono σ d) a b = d a * J (σ a) (σ b) * d b := by
  have h1 : ∀ l, ((mono σ d)ᵀ * J) a l = d a * J (σ a) l := by
    intro l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mono, Matrix.of_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ b)]
  · rw [h1]; simp [mono]
  · intro l _ hl
    simp [mono, hl]
  · simp

theorem diag_transpose_mul_mul (t : Fin N → ℂˣ) (J : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    ((diag t).valᵀ * J * (diag t).val) a b = t a * J a b * t b := by
  rw [diag_val, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Diagonal matrices of the compact torus. -/
def torus : (Fin N → Circle) →* ComplexGL N :=
  diag.comp (MonoidHom.pi fun i => Circle.toUnits.comp (Pi.evalMonoidHom (fun _ => Circle) i))

theorem continuous_torus : Continuous (torus (N := N)) := by
  have hv : Continuous fun t : Fin N → Circle => (torus t).val :=
    Continuous.matrix_diagonal (continuous_pi fun i =>
      continuous_subtype_val.comp (continuous_apply i))
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  have e : (fun t : Fin N → Circle => ((torus t)⁻¹ : ComplexGL N).val) =
      fun t => (torus t⁻¹).val := by
    funext t; rw [map_inv]
  rw [e]
  exact hv.comp continuous_inv

end Monomial

open Monomial

/-- Monomial data for the dual group `SplitBC.dual b n`: characters `χ i` of `ℂˣ` on the
coordinate lines, and the monomial image `e_k ↦ d_k e_{σ k}` of `j`. -/
structure MonomialDatum (b : SplitBC.Family) (n : ℕ) where
  χ : Fin (SplitBC.size (SplitBC.opposite b) n) → (ComplexWeil →ₜ* ℂˣ)
  σ : Equiv.Perm (Fin (SplitBC.size (SplitBC.opposite b) n))
  d : Fin (SplitBC.size (SplitBC.opposite b) n) → ℂˣ
  rev : ∀ i, σ i.rev = (σ i).rev
  dual : ∀ i z, χ i.rev z = (χ i z)⁻¹
  conj : ∀ i z, χ (σ i) (star z) = χ i z
  invol : ∀ i, σ (σ i) = i
  sq : ∀ i, d (σ i) * d i = χ i (-1)
  form : ∀ i, (d i : ℂ) * d i.rev * SplitBC.gram (SplitBC.opposite b) n ℂ (σ i) (σ i).rev =
    SplitBC.gram (SplitBC.opposite b) n ℂ i i.rev
  unit : ∀ i z, ‖(χ i z : ℂ)‖ = 1
  det : SplitBC.opposite b = .oddSO →
    (∀ z, ∏ i, (χ i z : ℂ) = 1) ∧ (Equiv.Perm.sign σ : ℂ) * ∏ i, (d i : ℂ) = 1

namespace MonomialDatum

variable {b : SplitBC.Family} {n : ℕ} (D : MonomialDatum b n)

/-- The restriction to `ℂˣ`: `z ↦ diag(χ_i(z))`. -/
def complex : ComplexWeil →* ComplexGL (SplitBC.size (SplitBC.opposite b) n) :=
  diag.comp (MonoidHom.pi fun i => (D.χ i).toMonoidHom)

theorem complex_val (z : ComplexWeil) :
    (D.complex z).val = diagonal (fun i => (D.χ i z : ℂ)) := rfl

/-- The image of `j`. -/
def jImage : ComplexGL (SplitBC.size (SplitBC.opposite b) n) := monoGL D.σ D.d

theorem jImage_conj (z : ComplexWeil) : D.jImage * D.complex z = D.complex (star z) * D.jImage :=
  monoGL_mul_diag _ _ _ _ fun k => D.conj k z

theorem jImage_sq : D.jImage * D.jImage = D.complex (-1) := by
  rw [jImage, monoGL_sq _ _ D.invol]
  apply Units.ext
  rw [diag_val, complex_val]
  congr 1
  funext k
  rw [D.sq k]

/-- The matrix homomorphism of `W_ℝ`. -/
def toGL : RealWeil →* ComplexGL (SplitBC.size (SplitBC.opposite b) n) :=
  weilLift D.complex D.jImage D.jImage_conj D.jImage_sq

theorem toGL_ofComplex (z : ComplexWeil) : D.toGL (RealWeil.ofComplex z) = D.complex z :=
  weilLift_ofComplex _ _ _ _ z

theorem gram_apply (a c : Fin (SplitBC.size (SplitBC.opposite b) n)) :
    SplitBC.gram (SplitBC.opposite b) n ℂ a c =
      if c = a.rev then SplitBC.gram (SplitBC.opposite b) n ℂ a a.rev else 0 := by
  by_cases h : c = a.rev
  · subst h; rw [ite_eq_left rfl]
  · rw [ite_eq_right h]
    simp [SplitBC.gram, h]

theorem det_mem (g : ComplexGL (SplitBC.size (SplitBC.opposite b) n))
    (hf : (g.val)ᵀ * SplitBC.gram (SplitBC.opposite b) n ℂ * g.val =
      SplitBC.gram (SplitBC.opposite b) n ℂ)
    (hd : SplitBC.opposite b = .oddSO → g.val.det = 1) : g ∈ SplitBC.dual b n := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [UnitaryGroup.mem_ofForm_iff]
    simpa using hf
  · split_ifs with h
    · rw [MonoidHom.mem_ker]
      exact Units.ext (hd h)
    · exact Subgroup.mem_top g

theorem complex_mem (z : ComplexWeil) : D.complex z ∈ SplitBC.dual b n := by
  refine det_mem _ ?_ ?_
  · ext a c
    change ((diag (fun i => D.χ i z)).valᵀ * SplitBC.gram (SplitBC.opposite b) n ℂ *
      (diag (fun i => D.χ i z)).val) a c = _
    rw [diag_transpose_mul_mul, gram_apply]
    by_cases h : c = a.rev
    · subst h
      rw [ite_eq_left rfl, D.dual, Units.val_inv_eq_inv_val]
      have := (D.χ a z).ne_zero
      field_simp
    · rw [ite_eq_right h, mul_zero, zero_mul]
  · intro h
    rw [complex_val, Matrix.det_diagonal]
    exact (D.det h).1 z

theorem mono_eq : mono D.σ D.d =
    ((D.σ.permMatrix ℂ)ᵀ * diagonal (fun k => (D.d k : ℂ))) := by
  ext i k
  simp only [mono, Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  by_cases h : i = D.σ k
  · rw [ite_eq_left h, ite_eq_left h.symm, one_mul]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul]

theorem jImage_mem : D.jImage ∈ SplitBC.dual b n := by
  refine det_mem _ ?_ ?_
  · ext a c
    change (((mono D.σ D.d)ᵀ * SplitBC.gram (SplitBC.opposite b) n ℂ * mono D.σ D.d :
      Matrix _ _ ℂ)) a c = _
    rw [mono_transpose_mul_mul, gram_apply (D.σ a) (D.σ c), gram_apply a c]
    by_cases h : c = a.rev
    · subst h
      rw [ite_eq_left (D.rev a), ite_eq_left rfl, mul_right_comm, D.form]
    · have h' : D.σ c ≠ (D.σ a).rev := by
        rw [← D.rev]
        exact fun e => h (D.σ.injective e)
      rw [ite_eq_right h, ite_eq_right h', mul_zero, zero_mul]
  · intro h
    change (mono D.σ D.d).det = 1
    rw [mono_eq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permutation,
      Matrix.det_diagonal]
    exact_mod_cast (D.det h).2

theorem toGL_mem (w : RealWeil) : D.toGL w ∈ SplitBC.dual b n := by
  change D.complex w.complexPart * (if w.parity then D.jImage else 1) ∈ _
  split_ifs
  · exact Subgroup.mul_mem _ (D.complex_mem _) D.jImage_mem
  · exact Subgroup.mul_mem _ (D.complex_mem _) (Subgroup.one_mem _)

/-- The homomorphism into the dual group. -/
def toDual : RealWeil →* SplitBC.dual b n := D.toGL.codRestrict _ D.toGL_mem

theorem isL : IsL (k := .archimedean) (W := RealWeil) D.toGL := by
  refine ⟨?_, ?_, ?_⟩
  · apply semisimpleOnWeil_of_complex
    intro z
    rw [D.toGL_ofComplex, complex_val]
    exact BaseChange.isSemisimple_toLin'_diagonal (fun i => (D.χ i z : ℂ))
  · apply continuous_of_complex
    simp only [D.toGL_ofComplex]
    have hv : Continuous fun z : ComplexWeil => (D.complex z).val :=
      Continuous.matrix_diagonal (continuous_pi fun i =>
        Units.continuous_val.comp (D.χ i).continuous)
    refine Units.continuous_iff.mpr ⟨hv, ?_⟩
    have e : (fun z : ComplexWeil => ((D.complex z)⁻¹ : ComplexGL _).val) =
        fun z => (D.complex z⁻¹).val := by
      funext z; rw [map_inv]
    rw [e]
    exact hv.comp continuous_inv
  · intro i k
    refine ⟨MvPolynomial.C ((D.toGL 1).val i k), fun _ => ?_⟩
    rw [MvPolynomial.eval_C]
    rfl

theorem bounded : BoundedOnWeil D.toGL := by
  apply boundedOnWeil_of_complex
  have hK : IsCompact (Set.range (torus (N := SplitBC.size (SplitBC.opposite b) n))) :=
    isCompact_range continuous_torus
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨z, rfl⟩
  refine ⟨fun i => ⟨(D.χ i z : ℂ), mem_sphere_zero_iff_norm.mpr (D.unit i z)⟩, ?_⟩
  apply Units.ext
  change diagonal _ = (D.toGL (RealWeil.ofComplex z)).val
  rw [D.toGL_ofComplex, complex_val]
  rfl

/-- The section of `^L G` for `G = Sp_{2(m+1)}` or `SO_{2(m+1)+1}`. -/
def toSection {b : SplitBC.Family} {m : ℕ} (D : MonomialDatum b (m + 1)) :
    (StandardClassical.bc b m).Section :=
  ⟨{ toFun := fun w => ⟨D.toDual w, w⟩
     map_one' := SemidirectProduct.ext (map_one _) rfl
     map_mul' := fun x y => SemidirectProduct.ext (by
        change D.toDual (x * y) = D.toDual x * D.toDual y
        exact map_mul _ x y) rfl },
    MonoidHom.ext fun _ => rfl⟩

theorem image_toSection {b : SplitBC.Family} {m : ℕ} (D : MonomialDatum b (m + 1))
    (w : RealWeil) : StandardClassical.image D.toSection w = D.toGL w := by
  change SplitBC.standard b (m + 1) (D.toDual w) * 1 = D.toGL w
  rw [mul_one]
  rfl

/-- The bounded parameter of a monomial datum. -/
def toParameter {b : SplitBC.Family} {m : ℕ} (D : MonomialDatum b (m + 1)) :
    StandardParameter (.bc b m) where
  sectionMap := D.toSection
  admissible := by
    have e : StandardClassical.image D.toSection = D.toGL :=
      MonoidHom.ext D.image_toSection
    rw [e]
    exact D.isL
  bounded := by
    have e : StandardClassical.image D.toSection = D.toGL :=
      MonoidHom.ext D.image_toSection
    rw [e]
    exact D.bounded

end MonomialDatum

end Langlands.Endoscopy.Real.TemperedParameter
