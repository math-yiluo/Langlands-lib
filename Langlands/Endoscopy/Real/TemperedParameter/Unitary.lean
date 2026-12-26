import Langlands.Endoscopy.Real.TemperedParameter.Even

/-! # Monomial bounded parameters of unitary groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Weil.Archimedean Parameter Parameter.UnitaryExtension Shimura.KottwitzDual
open scoped _root_.Matrix

namespace UnitaryMonomial

section Matrices

variable {ι : Type*} [DecidableEq ι]

/-- The matrix of `e_k ↦ a_k e_{τ k}`. -/
def mono (τ : Equiv.Perm ι) (a : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i k => if i = τ k then a k else 0

theorem mono_apply (τ : Equiv.Perm ι) (a : ι → ℂ) (i k : ι) :
    mono τ a i k = if i = τ k then a k else 0 := rfl

theorem mono_mul [Fintype ι] (τ σ : Equiv.Perm ι) (a c : ι → ℂ) :
    mono τ a * mono σ c = mono (τ * σ) (fun k => a (σ k) * c k) := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ k)]
  · simp only [mono_apply, ite_mul, Equiv.Perm.mul_apply, ite_true, zero_mul]
    exact if_congr Iff.rfl rfl rfl
  · intro l _ hl
    rw [mono_apply σ, ite_eq_right_of_eq_false _ _ (eq_false hl), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mono_one [Fintype ι] : mono (1 : Equiv.Perm ι) (fun _ => 1) = 1 := by
  ext i k
  rw [mono_apply, Matrix.one_apply, Equiv.Perm.one_apply]

end Matrices

variable {N : ℕ}

/-- The invertible monomial matrix of an involution `τ` and units `a`. -/
def monoGL (τ : Equiv.Perm (Fin N)) (hτ : ∀ k, τ (τ k) = k) (a : Fin N → ℂˣ) :
    ComplexGL N where
  val := mono τ fun k => (a k : ℂ)
  inv := mono τ fun k => ((a (τ k))⁻¹ : ℂˣ)
  val_inv := by
    rw [mono_mul, show τ * τ = 1 from Equiv.ext hτ, ← mono_one]
    congr 1
    funext k
    exact Units.mul_inv (a (τ k))
  inv_val := by
    rw [mono_mul, show τ * τ = 1 from Equiv.ext hτ, ← mono_one]
    congr 1
    funext k
    rw [hτ]
    exact Units.inv_mul (a k)

theorem monoGL_val (τ : Equiv.Perm (Fin N)) (hτ : ∀ k, τ (τ k) = k) (a : Fin N → ℂˣ) :
    (monoGL τ hτ a).val = mono τ fun k => (a k : ℂ) := rfl

/-- The diagonal matrix of a family of units. -/
def diagGL : (Fin N → ℂˣ) →* ComplexGL N where
  toFun c := ⟨Matrix.diagonal fun k => (c k : ℂ), Matrix.diagonal fun k => ((c k)⁻¹ : ℂˣ),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
  map_one' := Units.ext (by simp)
  map_mul' c d := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

theorem diagGL_val (c : Fin N → ℂˣ) : (diagGL c).val = Matrix.diagonal fun k => (c k : ℂ) :=
  rfl

theorem continuous_diagGL {X : Type*} [TopologicalSpace X] (c : X → Fin N → ℂˣ)
    (hc : ∀ k, Continuous fun x => c x k) : Continuous fun x => diagGL (c x) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Continuous.matrix_diagonal (continuous_pi fun k => Units.continuous_val.comp (hc k))
  · have e : (fun x => ((diagGL (c x))⁻¹ : ComplexGL N).val) =
        fun x => Matrix.diagonal fun k => (((c x k)⁻¹ : ℂˣ) : ℂ) := by
      funext x
      rw [← map_inv]
      rfl
    rw [e]
    exact Continuous.matrix_diagonal
      (continuous_pi fun k => Units.continuous_coe_inv.comp (hc k))

theorem isSemisimple_diagGL (c : Fin N → ℂˣ) :
    Module.End.IsSemisimple (Matrix.toLin' (diagGL c).val) :=
  EvenMonomial.isSemisimple_diagonal _

theorem continuous_circleToUnits : Continuous (Circle.toUnits : Circle → ℂˣ) := by
  refine Units.continuous_iff.mpr ⟨continuous_subtype_val, ?_⟩
  have e : (fun t : Circle => ((Circle.toUnits t)⁻¹ : ℂˣ).val) = fun t => ((t⁻¹ : Circle) : ℂ) := by
    funext t
    rw [← map_inv]
    rfl
  rw [e]
  exact continuous_subtype_val.comp continuous_inv

/-- The diagonal matrices with entries of norm one lie in a compact set. -/
theorem exists_compact_diagGL : ∃ K : Set (ComplexGL N), IsCompact K ∧
    ∀ c : Fin N → ℂˣ, (∀ k, ‖(c k : ℂ)‖ = 1) → diagGL c ∈ K := by
  refine ⟨Set.range fun t : Fin N → Circle => diagGL fun k => Circle.toUnits (t k),
    isCompact_range (continuous_diagGL _ fun k =>
      continuous_circleToUnits.comp (continuous_apply k)), fun c hc => ?_⟩
  exact ⟨fun k => ⟨(c k : ℂ), mem_sphere_zero_iff_norm.mpr (hc k)⟩,
    congrArg diagGL (funext fun k => Units.ext rfl)⟩

/-- `ℂˣ ≃ H`, the image of `ofComplex` in `W_ℝ`. -/
def incEquiv : ComplexWeil ≃* Unitary.H :=
  MonoidHom.ofInjective (f := RealWeil.ofComplex.toMonoidHom)
    fun _ _ h => congrArg RealWeil.complexPart h

theorem incEquiv_apply (z : ComplexWeil) : incEquiv z = Unitary.inc z := Subtype.ext rfl

/-- The representation `h ↦ diag(ψ_k(h))` of `H ≅ ℂˣ`. -/
def rho (ψ : Fin N → ComplexWeil →ₜ* ℂˣ) : Unitary.H →* ComplexGL N :=
  diagGL.comp ((MonoidHom.pi fun k => (ψ k).toMonoidHom).comp incEquiv.symm.toMonoidHom)

theorem rho_inc (ψ : Fin N → ComplexWeil →ₜ* ℂˣ) (z : ComplexWeil) :
    rho ψ (Unitary.inc z) = diagGL fun k => ψ k z := by
  rw [← incEquiv_apply]
  change diagGL (fun k => ψ k (incEquiv.symm (incEquiv z))) = _
  rw [MulEquiv.symm_apply_apply]

theorem action_ofComplex (z : ComplexWeil) :
    action Unitary.H Unitary.jLift.index N (RealWeil.ofComplex z) = 1 := by
  have hm : RealWeil.ofComplex z ∈ Unitary.H := ⟨z, rfl⟩
  simp [action, hm]

/-- The matrix coordinate of a section of `^L U_N` at `z j^ε`: `ρ(z) C^ε`, with `ρ` the
restriction to `ℂˣ` and `C` the image of `j`. -/
theorem section_left (s : Unitary.USection N) (w : RealWeil) :
    (s.hom w).left = Unitary.restriction s w.complexPart *
      (if w.parity then (s.hom RealWeil.j).left else 1) := by
  cases hw : w.parity with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    conv_lhs => rw [eq_ofComplex w hw]
    rfl
  | true =>
    simp only [↓reduceIte]
    conv_lhs => rw [eq_ofComplex_mul_j w hw]
    rw [map_mul, SemidirectProduct.mul_left, s.proj, action_ofComplex, MulAut.one_apply]
    rfl

end UnitaryMonomial

open UnitaryMonomial

/-- A diagonal representation of `W_ℂ` equipped with a conjugate-dual form of sign `ε`.
The data are unitary characters `ψ k` of `ℂˣ` on the lines indexed by `ι` and the
monomial matrix `A : e_k ↦ a_k e_{τ k}` of a form with `ᵗψ(z̄) A ψ(z) = A` (`dual`) and
`ᵗA = ε A ψ(-1)` (`sign`). -/
structure UDatum (ι : Type*) [Fintype ι] [DecidableEq ι] (ε : ℂˣ) where
  ψ : ι → (ComplexWeil →ₜ* ℂˣ)
  τ : Equiv.Perm ι
  a : ι → ℂˣ
  invol : ∀ k, τ (τ k) = k
  dual : ∀ k z, ψ (τ k) (star z) * ψ k z = 1
  sign : ∀ k, a (τ k) = ε * ψ k (-1) * a k
  unit : ∀ k z, ‖(ψ k z : ℂ)‖ = 1

namespace UDatum

section Blocks

variable {ε : ℂˣ}

theorem star_neg_one : star (-1 : ComplexWeil) = -1 := Units.ext (by simp)

/-- A pair of a character `χ` and its conjugate dual `χ'`, `χ'(z) = χ(z̄)⁻¹`, exchanged by
`τ`. -/
def pair (χ χ' : ComplexWeil →ₜ* ℂˣ) (hd : ∀ z, χ' (star z) * χ z = 1)
    (hu : ∀ z, ‖(χ z : ℂ)‖ = 1) (hu' : ∀ z, ‖(χ' z : ℂ)‖ = 1) (hε : ε * ε = 1) :
    UDatum (Unit ⊕ Unit) ε where
  ψ := Sum.elim (fun _ => χ) (fun _ => χ')
  τ := Equiv.sumComm Unit Unit
  a := Sum.elim (fun _ => 1) (fun _ => ε * χ (-1))
  invol x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  dual x z := by
    rcases x with ⟨⟩ | ⟨⟩
    · exact hd z
    · show χ (star z) * χ' z = 1
      have h := hd (star z)
      rw [star_star] at h
      rw [mul_comm, h]
  sign x := by
    rcases x with ⟨⟩ | ⟨⟩
    · show ε * χ (-1) = ε * χ (-1) * 1
      rw [mul_one]
    · show (1 : ℂˣ) = ε * χ' (-1) * (ε * χ (-1))
      have h := hd (-1)
      rw [star_neg_one] at h
      rw [mul_mul_mul_comm, hε, one_mul, h]
  unit x z := by
    rcases x with ⟨⟩ | ⟨⟩
    · exact hu z
    · exact hu' z

/-- A line with the character `(z/|z|)^m`, fixed by `τ`; the sign condition is
`ε (-1)^m = 1`. -/
def single (m : ℤ) (hm : ε * (-1) ^ m = 1) : UDatum Unit ε where
  ψ _ := UnitChar.angular m
  τ := 1
  a _ := 1
  invol _ := rfl
  dual _ z := by
    show UnitChar.angular m (star z) * UnitChar.angular m z = 1
    rw [UnitChar.angular_star, inv_mul_cancel]
  sign _ := by
    show (1 : ℂˣ) = ε * UnitChar.angular m (-1) * 1
    rw [UnitChar.angular_neg_one, mul_one, hm]
  unit _ z := UnitChar.angular_unit m z

end Blocks

section Sums

variable {ε : ℂˣ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The direct sum of two data. -/
def append (D : UDatum ι ε) (E : UDatum κ ε) : UDatum (ι ⊕ κ) ε where
  ψ := Sum.elim D.ψ E.ψ
  τ := Equiv.sumCongr D.τ E.τ
  a := Sum.elim D.a E.a
  invol x := by
    rcases x with i | i
    · exact congrArg Sum.inl (D.invol i)
    · exact congrArg Sum.inr (E.invol i)
  dual x z := by
    rcases x with i | i
    · exact D.dual i z
    · exact E.dual i z
  sign x := by
    rcases x with i | i
    · exact D.sign i
    · exact E.sign i
  unit x z := by
    rcases x with i | i
    · exact D.unit i z
    · exact E.unit i z

/-- Transport along a bijection `e : κ ≃ ι`. -/
def reindex (e : κ ≃ ι) (D : UDatum ι ε) : UDatum κ ε where
  ψ k := D.ψ (e k)
  τ := e.symm.permCongr D.τ
  a k := D.a (e k)
  invol k := by
    apply e.injective
    rw [EvenDatum.apply_permCongr, EvenDatum.apply_permCongr, D.invol]
  dual k z := by
    show D.ψ (e (e.symm.permCongr D.τ k)) (star z) * D.ψ (e k) z = 1
    rw [EvenDatum.apply_permCongr]
    exact D.dual _ z
  sign k := by
    show D.a (e (e.symm.permCongr D.τ k)) = ε * D.ψ (e k) (-1) * D.a (e k)
    rw [EvenDatum.apply_permCongr]
    exact D.sign _
  unit k z := D.unit _ z

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The direct sum of a finite family of data. -/
def family (D : α → UDatum β ε) : UDatum (α × β) ε where
  ψ x := (D x.1).ψ x.2
  τ := Equiv.prodCongrRight fun a => (D a).τ
  a x := (D x.1).a x.2
  invol x := Prod.ext rfl ((D x.1).invol x.2)
  dual x z := (D x.1).dual x.2 z
  sign x := (D x.1).sign x.2
  unit x z := (D x.1).unit x.2 z

end Sums

section Parameter

variable {N : ℕ} (D : UDatum (Fin N) ((-1) ^ (N - 1)))

/-- The matrix `A` of the form. -/
def form : ComplexGL N := monoGL D.τ D.invol D.a

/-- The image `C = A⁻¹ J` of `j`, so that `A = J C⁻¹` for the signed antidiagonal `J`. -/
def jImage : ComplexGL N := D.form⁻¹ * signedAntidiagonalUnit N ℂ

theorem gram_conditions :
    (∀ h, (rho D.ψ (Unitary.jLift.data.c h)).valᵀ * D.form.val * (rho D.ψ h).val =
      D.form.val) ∧
    D.form.valᵀ = ((-1 : ℂ) ^ (N - 1)) • (D.form.val * (rho D.ψ Unitary.jLift.data.d).val) := by
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := incEquiv.surjective h
    rw [incEquiv_apply, Unitary.j_action, rho_inc, rho_inc, diagGL_val, diagGL_val,
      Matrix.diagonal_transpose]
    ext i k
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, form, monoGL_val, mono_apply]
    split_ifs with hik
    · subst hik
      rw [mul_right_comm, ← Units.val_mul, D.dual, Units.val_one, one_mul]
    · simp
  · rw [Unitary.j_square, rho_inc, diagGL_val]
    ext i k
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.mul_diagonal, form,
      monoGL_val, mono_apply, smul_eq_mul]
    by_cases hik : i = D.τ k
    · subst hik
      rw [ite_eq_left_of_eq_true _ _ (eq_true (D.invol k).symm), ite_eq_left_of_eq_true _ _ (eq_true rfl),
        D.sign k]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      ring
    · have hki : ¬ k = D.τ i := fun e => hik (by rw [e, D.invol])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hki), ite_eq_right_of_eq_false _ _ (eq_false hik), zero_mul,
        mul_zero]

theorem relations (hN : 0 < N) : Relations Unitary.jLift (rho D.ψ) D.jImage := by
  refine (gram RealWeil Unitary.H Unitary.jLift N hN (rho D.ψ) D.jImage).mpr ?_
  have hA : signedAntidiagonalUnit N ℂ * D.jImage⁻¹ = D.form := by
    rw [jImage, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [hA]
  exact D.gram_conditions

/-- The section with restriction `diag(ψ_k)` to `ℂˣ` and image `C` of `j`, from the
reconstruction of sections from the two relations. -/
def toSection (hN : 0 < N) : Unitary.USection N :=
  Classical.choose (((reconstruction RealWeil Unitary.H Unitary.jLift N hN).1 (rho D.ψ)
    D.jImage).mp (D.relations hN))

theorem toSection_spec (hN : 0 < N) :
    (D.toSection hN).restrict = rho D.ψ ∧ ((D.toSection hN).hom RealWeil.j).left = D.jImage :=
  Classical.choose_spec (((reconstruction RealWeil Unitary.H Unitary.jLift N hN).1 (rho D.ψ)
    D.jImage).mp (D.relations hN))

theorem restriction_toSection (hN : 0 < N) (z : ComplexWeil) :
    Unitary.restriction (D.toSection hN) z = diagGL fun k => D.ψ k z := by
  change (D.toSection hN).restrict (Unitary.inc z) = _
  rw [(D.toSection_spec hN).1, rho_inc]

theorem left_toSection (hN : 0 < N) (w : RealWeil) :
    ((D.toSection hN).hom w).left =
      diagGL (fun k => D.ψ k w.complexPart) * (if w.parity then D.jImage else 1) := by
  rw [section_left, restriction_toSection, (D.toSection_spec hN).2]

theorem continuous_left (hN : 0 < N) : Continuous fun w => ((D.toSection hN).hom w).left := by
  have e : (fun w => ((D.toSection hN).hom w).left) = fun w =>
      diagGL (fun k => D.ψ k w.complexPart) *
        (fun b : Bool => if b then D.jImage else 1) w.parity :=
    funext (D.left_toSection hN)
  rw [e]
  exact (continuous_diagGL _ fun k => (D.ψ k).continuous.comp RealWeil.continuous_complexPart).mul
    ((continuous_of_discreteTopology (f := fun b : Bool => if b then D.jImage else 1)).comp
      RealWeil.continuous_parity)

theorem bounded_left (hN : 0 < N) : BoundedOnWeil fun w => ((D.toSection hN).hom w).left := by
  obtain ⟨K, hK, hmem⟩ := exists_compact_diagGL (N := N)
  have hK' : IsCompact (K ∪ (fun g => g * D.jImage) '' K) :=
    hK.union (hK.image (continuous_id.mul continuous_const))
  refine hK'.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK'.isClosed)
  rintro _ ⟨w, rfl⟩
  have hd := hmem (fun k => D.ψ k w.complexPart) fun k => D.unit k _
  show ((D.toSection hN).hom w).left ∈ _
  rw [D.left_toSection hN]
  cases w.parity
  · left
    simpa using hd
  · exact Or.inr ⟨_, hd, rfl⟩

theorem semisimple (hN : 0 < N) :
    SemisimpleOnWeil fun z : ComplexWeil => Unitary.restriction (D.toSection hN) z := by
  intro z
  show Module.End.IsSemisimple (Matrix.toLin' (Unitary.restriction (D.toSection hN) z).val)
  rw [D.restriction_toSection hN]
  exact isSemisimple_diagGL _

/-- The bounded parameter of a monomial datum. -/
def toParameter (hN : 0 < N) : UnitaryParameter N where
  param := D.toSection hN
  cont := D.continuous_left hN
  bounded := D.bounded_left hN
  semisimple := D.semisimple hN

end Parameter

end UDatum

/-- The parameter `w ↦ (1, w)`; for `N = 0` it is the only one. -/
def UnitaryParameter.trivial (N : ℕ) : UnitaryParameter N where
  param := ⟨SemidirectProduct.inr, fun _ => rfl⟩
  cont := by
    show Continuous fun _ : RealWeil => (1 : ComplexGL N)
    exact continuous_const
  bounded := by
    show IsCompact (closure (Set.range fun _ : RealWeil => (1 : ComplexGL N)))
    rw [Set.range_const, closure_singleton]
    exact isCompact_singleton
  semisimple z := by
    show Module.End.IsSemisimple (Matrix.toLin' (1 : ComplexGL N).val)
    rw [Units.val_one, ← Matrix.diagonal_one]
    exact EvenMonomial.isSemisimple_diagonal _

/-- Block data of a tempered parameter of `U_N` attached to a cuspidal Levi subgroup
`GL_1(ℂ)^c × U_{N-2c}`: the characters `(z/|z|)^k (z z̄)^{iν}` of the `GL_1(ℂ)` blocks and the
residual weights `m_i` with `m_i ≡ N - 1 (mod 2)`. -/
structure UData (N : ℕ) where
  blocks : ℕ
  residualRank : ℕ
  block : Fin blocks → ℤ × ℝ
  weight : Fin residualRank → ℤ
  parity : ∀ i, Even (weight i - ((N - 1 : ℕ) : ℤ))
  rank : residualRank + 2 * blocks = N

namespace UData

/-- The character `(z/|z|)^k (z z̄)^{iν}` of `ℂˣ`. -/
def blockChar (p : ℤ × ℝ) : ComplexWeil →ₜ* ℂˣ := UnitChar.angular p.1 * UnitChar.norm p.2

/-- Its conjugate dual `z ↦ χ(z̄)⁻¹ = (z/|z|)^k (z z̄)^{-iν}`. -/
def blockDual (p : ℤ × ℝ) : ComplexWeil →ₜ* ℂˣ := UnitChar.angular p.1 * (UnitChar.norm p.2)⁻¹

theorem blockDual_star (p : ℤ × ℝ) (z : ComplexWeil) : blockDual p (star z) * blockChar p z = 1 := by
  simp only [blockDual, blockChar, ContinuousMonoidHom.mul_apply, UnitChar.inv_apply,
    UnitChar.angular_star, UnitChar.norm_star]
  rw [mul_mul_mul_comm, inv_mul_cancel, inv_mul_cancel, one_mul]

theorem blockChar_unit (p : ℤ × ℝ) (z : ComplexWeil) : ‖(blockChar p z : ℂ)‖ = 1 := by
  simp only [blockChar, ContinuousMonoidHom.mul_apply, Units.val_mul, norm_mul,
    UnitChar.angular_unit, UnitChar.norm_unit, mul_one]

theorem blockDual_unit (p : ℤ × ℝ) (z : ComplexWeil) : ‖(blockDual p z : ℂ)‖ = 1 := by
  simp only [blockDual, ContinuousMonoidHom.mul_apply, UnitChar.inv_apply, Units.val_mul,
    norm_mul, UnitChar.angular_unit, Units.val_inv_eq_inv_val, norm_inv, UnitChar.norm_unit,
    inv_one, mul_one]

theorem sign_sq (N : ℕ) : ((-1 : ℂˣ) ^ (N - 1)) * (-1) ^ (N - 1) = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

variable {N : ℕ} (D : UData N)

theorem sign_weight (i : Fin D.residualRank) : ((-1 : ℂˣ) ^ (N - 1)) * (-1) ^ D.weight i = 1 := by
  rw [← zpow_natCast, ← zpow_add]
  have h : Even (((N - 1 : ℕ) : ℤ) + D.weight i) := by
    have := (D.parity i).add (even_two_mul ((N - 1 : ℕ) : ℤ))
    convert this using 1
    ring
  exact h.neg_one_zpow

/-- The index set of the coordinates of `datum`: residual lines, then `GL_1(ℂ)` pairs. -/
abbrev Coord : Type := (Fin D.residualRank × Unit) ⊕ (Fin D.blocks × (Unit ⊕ Unit))

theorem card_coord : Fintype.card D.Coord = N := by
  simp only [Coord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have h := D.rank
  omega

/-- The monomial datum: the residual lines `(z/|z|)^{m_i}`, then the pairs `χ ⊕ χ^{c∨}` of
the `GL_1(ℂ)` blocks. -/
def datum : UDatum D.Coord ((-1) ^ (N - 1)) :=
  UDatum.append
    (UDatum.family fun i => UDatum.single (D.weight i) (D.sign_weight i))
    (UDatum.family fun i => UDatum.pair (blockChar (D.block i)) (blockDual (D.block i))
      (blockDual_star _) (blockChar_unit _) (blockDual_unit _) (sign_sq N))

/-- The bounded parameter of block data, in coordinates indexed by some bijection of `Fin N`
with `Coord`; for `N = 0` it is the trivial parameter. -/
def parameter : UnitaryParameter N :=
  if hN : 0 < N then
    (D.datum.reindex (Fintype.equivOfCardEq (by rw [D.card_coord, Fintype.card_fin]))).toParameter
      hN
  else UnitaryParameter.trivial N

end UData

end Langlands.Endoscopy.Real.TemperedParameter
