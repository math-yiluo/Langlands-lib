import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviAssembly
import Langlands.Endoscopy.Real.TemperedParameter.Unitary

/-! # The bounded matrix parameter of a real general linear block

Use the actual representation `realModel` of a list of real Weil blocks.
After restriction to the complex Weil group it admits diagonal coordinates.
The exponent condition puts those diagonal coordinates in a compact torus.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.Weil.Archimedean Langlands.Endoscopy.Parameter Langlands.LocalFactor.Archimedean
  Langlands.RealReductive Langlands.Archimedean Langlands.Endoscopy.Real.TemperedParameter
  Langlands.Endoscopy.Real.TemperedParameter.UnitaryMonomial
open scoped _root_.Matrix

universe w

/-- A diagonal realization of the restriction to `ℂˣ`, by unitary characters. -/
def HasUnitaryRestriction (A : FiniteRepresentation.ContinuousObjects.{0, 0} RealWeil) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : A.val.obj ≃ₗ[ℂ] (ι → ℂ))
    (χ : ι → ComplexWeil →ₜ* ℂˣ), (∀ i z, ‖(χ i z : ℂ)‖ = 1) ∧
    ∀ z v i, e (A.val.representation (RealWeil.ofComplex z) v) i = (χ i z : ℂ) * e v i

theorem norm_real_character_of_exponent_re_zero {d : RealCharacterData}
    (hd : d.exponent.re = 0) (x : ℝˣ) : ‖(d.character x : ℂ)‖ = 1 := by
  have hx : 0 < |(x : ℝ)| := abs_pos.mpr x.ne_zero
  rw [d.character_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_abs, div_self hx.ne', one_pow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hd,
    Real.rpow_zero]

theorem hasUnitaryRestriction_block (b : RealBlock) (hb : realBlockExponent b = 0) :
    HasUnitaryRestriction b.representation := by
  let e := (LinearEquiv.funUnique Unit ℂ ℂ).symm
  cases b with
  | character d =>
    refine ⟨Unit, inferInstance, e, fun _ => d.character.comp complexNorm,
      fun _ z => norm_real_character_of_exponent_re_zero (d := d) hb _, ?_⟩
    intro z v i
    exact realCharacter_ofComplex d.character z v
  | induced d =>
    let f := (e.prodCongr e).trans (LinearEquiv.sumArrowLequivProdArrow Unit Unit ℂ ℂ).symm
    refine ⟨Unit ⊕ Unit, inferInstance, f,
      Sum.elim (fun _ => d.character) (fun _ => conjugateCharacter d.character), ?_, ?_⟩
    · intro i z
      cases i with
      | inl _ => exact ComplexClassical.norm_character_of_exponent_re_zero (d := d) hb z
      | inr _ => exact ComplexClassical.norm_character_of_exponent_re_zero (d := d) hb (star z)
    · intro z v i
      change ℂ × ℂ at v
      change f (twoDimensionalAction d.character (RealWeil.ofComplex z) v) i = _
      rw [twoDimensionalAction_ofComplex]
      cases i <;> rfl

theorem HasUnitaryRestriction.sum {A B : FiniteRepresentation.ContinuousObjects.{0, 0} RealWeil}
    (hA : HasUnitaryRestriction A) (hB : HasUnitaryRestriction B) :
    HasUnitaryRestriction (continuousSum A B) := by
  obtain ⟨ι, _, e, χ, he, hχ⟩ := hA
  obtain ⟨κ, _, f, ψ, hf, hψ⟩ := hB
  refine ⟨ι ⊕ κ, inferInstance, (e.prodCongr f).trans
    (LinearEquiv.sumArrowLequivProdArrow ι κ ℂ ℂ).symm, Sum.elim χ ψ, ?_, ?_⟩
  · rintro (i|j) z
    · exact he i z
    · exact hf j z
  · intro z v i
    rcases i with i | j
    · exact hχ z (Prod.fst v) i
    · exact hψ z (Prod.snd v) j

theorem hasUnitaryRestriction_realModel {ds : List RealBlock} (hd : IsBoundedReal ds) :
    HasUnitaryRestriction (realModel ds) := by
  induction ds with
  | nil => exact ⟨Fin 0, inferInstance, LinearEquiv.refl ℂ (Fin 0 → ℂ), Fin.elim0,
      fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  | cons d ds ih =>
    exact (hasUnitaryRestriction_block d (hd d List.mem_cons_self)).sum
      (ih fun x hx => hd x (List.mem_cons_of_mem _ hx))

variable {n : ℕ} {ds : List RealBlock}

/-- Change coordinates in the entire Weil representation, including the action of `j`. -/
def realWeilMatrix (ds : List RealBlock) (e : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ)) :
    RealWeil →* ComplexGL n :=
  Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp
    ((Units.map (e.conjAlgEquiv ℂ).toAlgHom.toMonoidHom).comp
      (realModel ds).val.representation.asGroupHom)

theorem realWeilMatrix_apply (e : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ))
    (g : RealWeil) (v : Fin n → ℂ) :
    (Matrix.GeneralLinearGroup.toLin (realWeilMatrix ds e g)).val v =
      e ((realModel ds).val.representation g (e.symm v)) := by
  unfold realWeilMatrix
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rfl

/-- Every list of rank `n` with zero real exponents has a basis in which its
restriction to `ℂˣ` is diagonal and unitary. -/
theorem exists_realWeilMatrix_diagonal (hd : IsBoundedReal ds) (hr : realRank ds = n) :
    ∃ (e : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ)) (χ : Fin n → ComplexWeil →ₜ* ℂˣ),
      (∀ i z, ‖(χ i z : ℂ)‖ = 1) ∧ ∀ z,
        realWeilMatrix ds e (RealWeil.ofComplex z) = diagGL (fun i => χ i z) := by
  obtain ⟨ι, _, f, ψ, hψ, hf⟩ := hasUnitaryRestriction_realModel hd
  have hc : Fintype.card ι = n := by
    rw [← Module.finrank_pi ℂ, ← f.finrank_eq]
    exact (realModel_rank ds).trans hr
  let a := (Fintype.equivFinOfCardEq hc).symm
  let e := f.trans (LinearEquiv.funCongrLeft ℂ ℂ a)
  refine ⟨e, fun i => ψ (a i), fun i z => hψ _ z, fun z => ?_⟩
  apply Matrix.GeneralLinearGroup.toLin.injective
  apply Units.ext
  apply LinearMap.ext
  intro v
  funext i
  rw [realWeilMatrix_apply, Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply,
    diagGL_val, Matrix.mulVec_diagonal]
  have h : e ((realModel ds).val.representation (RealWeil.ofComplex z) (e.symm v)) i =
      (ψ (a i) z : ℂ) * e (e.symm v) i := hf z (e.symm v) (a i)
  rwa [e.apply_symm_apply] at h

/-- Changing the basis conjugates the representation by one matrix for all Weil elements. -/
theorem realWeilMatrix_conjugate (e f : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ)) :
    ∃ g : ComplexGL n, ∀ w, realWeilMatrix ds f w = g * realWeilMatrix ds e w * g⁻¹ := by
  let a := e.symm.trans f
  let u := LinearMap.GeneralLinearGroup.ofLinearEquiv a
  let g : ComplexGL n := Matrix.GeneralLinearGroup.toLin.symm u
  have hg : Matrix.GeneralLinearGroup.toLin g = u :=
    Matrix.GeneralLinearGroup.toLin.apply_symm_apply u
  refine ⟨g, fun w => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Matrix.GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, hg]
  apply Units.ext
  apply LinearMap.ext
  intro v
  change (Matrix.GeneralLinearGroup.toLin (realWeilMatrix ds f w)).val (f (e.symm v)) =
    f (e.symm ((Matrix.GeneralLinearGroup.toLin (realWeilMatrix ds e w)).val v))
  rw [realWeilMatrix_apply, realWeilMatrix_apply, f.symm_apply_apply, e.symm_apply_apply]

/-- Relative compactness in `GL` holds for every choice of coordinates. -/
theorem boundedOnWeil_realWeilMatrix (hd : IsBoundedReal ds)
    (e : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ)) : BoundedOnWeil (realWeilMatrix ds e) := by
  have hr : realRank ds = n := by
    rw [← realModel_rank]
    exact e.finrank_eq.trans (Module.finrank_fin_fun ℂ)
  obtain ⟨f, χ, hχ, hf⟩ := exists_realWeilMatrix_diagonal hd hr
  obtain ⟨g, hg⟩ := realWeilMatrix_conjugate f e
  apply boundedOnWeil_of_complex
  obtain ⟨K, hK, hmem⟩ := exists_compact_diagGL (N := n)
  have hK' : IsCompact ((fun x => g * x * g⁻¹) '' K) :=
    hK.image ((continuous_const.mul continuous_id).mul continuous_const)
  refine hK'.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK'.isClosed)
  rintro _ ⟨z, rfl⟩
  change realWeilMatrix ds e (RealWeil.ofComplex z) ∈ _
  rw [hg, hf]
  exact ⟨_, hmem (fun i => χ i z) (fun i => hχ i z), rfl⟩

/-- A matrix representative of the real GL parameter on the exact Hilbert block,
with an explicit change of coordinates from the continuous Weil model. -/
def IsRealMatrixParameter (τ : HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (φ : LRep .archimedean RealWeil n) : Prop :=
  ∃ (ds : List RealBlock) (e : (realModel ds).val.obj ≃ₗ[ℂ] (Fin n → ℂ)),
    IsRealHilbertParameter τ ds ∧ IsBoundedReal ds ∧ φ.val = realWeilMatrix ds e

/-- Construct a bounded admissible matrix parameter from the list-valued GL correspondence. -/
theorem exists_realMatrixParameter
    {τ : HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    (hτ : ∃ ds, IsRealHilbertParameter τ ds ∧ IsBoundedReal ds) :
    ∃ φ, IsRealMatrixParameter τ φ := by
  obtain ⟨ds, h, hd⟩ := hτ
  have hr : realRank ds = n := by
    obtain ⟨_, _, _, hb⟩ := h
    exact hb.1
  obtain ⟨e, χ, _, he⟩ := exists_realWeilMatrix_diagonal hd hr
  let f := realWeilMatrix ds e
  have hL : IsL (k := .archimedean) (W := RealWeil) f := by
    refine ⟨semisimpleOnWeil_of_complex f ?_, continuous_of_complex f ?_, ?_⟩
    · intro z
      rw [show f (RealWeil.ofComplex z) = _ from he z]
      exact isSemisimple_diagGL _
    · rw [show (fun z => f (RealWeil.ofComplex z)) = _ from funext he]
      exact continuous_diagGL _ fun i => (χ i).continuous
    · intro i j
      exact ⟨MvPolynomial.C ((f 1).val i j), fun d => by rw [MvPolynomial.eval_C]; rfl⟩
  exact ⟨⟨f, hL⟩, ds, e, h, hd, rfl⟩

theorem IsRealMatrixParameter.tempered
    {τ : HilbertRepresentation.{0, w} (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    {φ : LRep .archimedean RealWeil n} (h : IsRealMatrixParameter τ φ) : TemperedL φ := by
  obtain ⟨ds, e, _, hd, he⟩ := h
  unfold TemperedL
  rw [he]
  exact boundedOnWeil_realWeilMatrix hd e

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
