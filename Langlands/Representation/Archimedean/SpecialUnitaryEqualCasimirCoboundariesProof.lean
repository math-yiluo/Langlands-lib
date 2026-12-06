import Langlands.Representation.Archimedean.ChevalleyEilenbergSquare
import Langlands.Representation.Archimedean.SpecialUnitaryEqualCasimirCoboundariesStatement
import Langlands.Representation.Archimedean.SpecialUnitaryRegularLaplacian
import Langlands.Representation.Archimedean.SpecialLinearUnitaryTrickProof

/-! # Vanishing of special unitary relative coboundaries for equal Casimirs -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open LieAlgebra.SpecialLinear (sl)
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {F : Type*} [AddCommGroup F] [Module ℂ F]
  {π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V} {σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F}

private theorem wedge_eq_zero_of_equal_casimirs
    (b : InnerProductSpace.Core ℂ V) (h : InnerProductSpace.Core ℂ F)
    (hb : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * Langlands.Shimura.signatureMatrix n p +
        Langlands.Shimura.signatureMatrix n p * (X : Matrix (Fin n) (Fin n) ℂ) = 0 →
      ∀ v w : V, b.inner (π X v) w + b.inner v (π X w) = 0)
    (hh : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
      ∀ v w : F, h.inner (σ X v) w + h.inner v (σ X w) = 0)
    (hΩ : ∀ t, slCasimir (lTensorLieHom V σ) t - slCasimir (rTensorLieHom F π) t = 0)
    {q : ℕ} {f : sl (Fin n) ℂ [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] F}
    (hf : f ∈ relativeCochains (lieTensorRepresentation π σ) (specialUnitaryCompactLie n p) q) :
    ∀ r, wedgeOperator (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r) f = 0 := by
  let A := rTensorLieHom F π
  let B := lTensorLieHom V σ
  let T := laplacianWedgeFamily n p A B
  let S := laplacianContractionFamily n p A B
  let E := slCasimirLeft ℂ (Fin n)
  have hTS := tensorInnerForm_laplacianFamily n p b h π σ hb hh
  have hE (x : sl (Fin n) ℂ) : ∃ c : Fin n × Fin n → ℂ, x = ∑ β, c β • E β :=
    ⟨_, eq_sum_smul_slCasimirLeft n x⟩
  have hAB : ∀ x y, A x * B y = B y * A x := rTensorLieHom_mul_lTensorLieHom π σ
  have hρ : ∀ x, lieTensorRepresentation π σ x = A x + B x := fun _ => rfl
  intro r
  apply alternatingMap_eq_zero_of_apply_comp_eq_zero E hE
  cases q with
  | zero =>
    have hlap (s : Fin 0 → Fin n × Fin n) :
        ∑ k, contractionOperator (S k) E (wedgeOperator (T k) f) (E ∘ s) = 0 := by
      exact (sum_laplacian_apply_zero n p A B _ hρ hAB f hf (E ∘ s)).trans (hΩ _)
    exact wedgeOperator_eq_zero_of_sum_laplacian_zero (tensorInnerForm b h) _ _ _ hTS
      (tensorInnerForm_re_nonneg b h) (tensorInnerForm_definite b h) f hlap r
  | succ q =>
    have hlap (s : Fin (q + 1) → Fin n × Fin n) :
        ∑ k, (contractionOperator (S k) E (wedgeOperator (T k) f) (E ∘ s) +
          wedgeOperator (T k) (contractionOperator (S k) E f) (E ∘ s)) = 0 := by
      exact (sum_laplacian_apply n p A B _ hρ hAB f hf (E ∘ s)).trans (hΩ _)
    exact (wedgeOperator_eq_zero_of_sum_laplacian (tensorInnerForm b h) _ _ _ hTS
      (tensorInnerForm_conj b h) (tensorInnerForm_re_nonneg b h) (tensorInnerForm_definite b h)
      f hlap r).1

private theorem compact_add_offBlock (X : sl (Fin n) ℂ) :
    specialUnitaryCompactBlock n p X +
      (specialUnitaryUpperBlock n p X + specialUnitaryLowerBlock n p X) = X := by
  rw [specialUnitaryCompactBlock_apply]
  abel

private theorem signature_conjugation (X : sl (Fin n) ℂ) :
    Langlands.Shimura.signatureMatrix n p * (X : Matrix (Fin n) (Fin n) ℂ) *
      Langlands.Shimura.signatureMatrix n p =
        (2 : ℂ) • (specialUnitaryCompactBlock n p X : Matrix (Fin n) (Fin n) ℂ) - ↑X := by
  have hX := congrArg (fun Z : sl (Fin n) ℂ => (Z : Matrix (Fin n) (Fin n) ℂ))
    (compact_add_offBlock (p := p) X)
  simp only [AddMemClass.coe_add] at hX
  calc
    _ = (specialUnitaryCompactBlock n p X : Matrix (Fin n) (Fin n) ℂ) -
        (specialUnitaryUpperBlock n p X : Matrix (Fin n) (Fin n) ℂ) -
        (specialUnitaryLowerBlock n p X : Matrix (Fin n) (Fin n) ℂ) := by
      rw [signatureMatrix_eq_sub, val_specialUnitaryCompactBlock, val_specialUnitaryUpperBlock,
        val_specialUnitaryLowerBlock]
      simp only [sub_mul, mul_sub]
      abel
    _ = _ := by
      rw [← hX, two_smul]
      abel

private theorem compactBlock_of_mem {X : sl (Fin n) ℂ}
    (hX : X ∈ specialUnitaryCompactLie n p) : specialUnitaryCompactBlock n p X = X := by
  let J := Langlands.Shimura.signatureMatrix n p
  change (X : Matrix (Fin n) (Fin n) ℂ) * J = J * (X : Matrix (Fin n) (Fin n) ℂ) at hX
  have h : J * (X : Matrix (Fin n) (Fin n) ℂ) * J = ↑X := by
    rw [← hX, mul_assoc, Langlands.Shimura.signatureMatrix_sq, mul_one]
  have he := (signature_conjugation (p := p) X).symm.trans h
  apply Subtype.ext
  apply (smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0))
  simpa only [two_smul] using sub_eq_iff_eq_add.mp he

private theorem bracket_mem_compact_of_offBlock {X Y : sl (Fin n) ℂ}
    (hX : specialUnitaryCompactBlock n p X = 0) (hY : specialUnitaryCompactBlock n p Y = 0) :
    ⁅X, Y⁆ ∈ specialUnitaryCompactLie n p := by
  let J := Langlands.Shimura.signatureMatrix n p
  have hx : J * (X : Matrix (Fin n) (Fin n) ℂ) * J = -↑X := by
    rw [signature_conjugation, hX]
    simp
  have hy : J * (Y : Matrix (Fin n) (Fin n) ℂ) * J = -↑Y := by
    rw [signature_conjugation, hY]
    simp
  have hmul (a b : Matrix (Fin n) (Fin n) ℂ) : J * (a * b) * J = (J * a * J) * (J * b * J) := by
    calc
      J * (a * b) * J = (J * a) * (J * J) * (b * J) := by
        rw [Langlands.Shimura.signatureMatrix_sq, mul_one]
        simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  let Z : sl (Fin n) ℂ := ⁅X, Y⁆
  have h : J * (Z : Matrix (Fin n) (Fin n) ℂ) * J = ↑Z := by
    change J * (↑(⁅X, Y⁆ : sl (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * J = ↑Z
    dsimp only [Z]
    simp only [LieAlgebra.SpecialLinear.sl_bracket, mul_sub, sub_mul, hmul, hx, hy, neg_mul_neg]
  change (Z : Matrix (Fin n) (Fin n) ℂ) * J = J * (Z : Matrix (Fin n) (Fin n) ℂ)
  have hJJ : J * J = 1 := Langlands.Shimura.signatureMatrix_sq n p
  simpa only [mul_assoc, hJJ, mul_one] using
    (congrArg (fun Z : Matrix (Fin n) (Fin n) ℂ => Z * J) h).symm

private theorem sum_laplacianWedgeFamily_apply_offBlock {X : sl (Fin n) ℂ}
    (hX : specialUnitaryCompactBlock n p X = 0) (w : V ⊗[ℂ] F) :
    ∑ r, laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r X w =
      lieTensorRepresentation π σ X w := by
  have h := compact_add_offBlock (p := p) X
  rw [hX, zero_add] at h
  rw [lieTensorRepresentation_apply_eq_add]
  simp only [Fin.sum_univ_four, laplacianWedgeFamily, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, LinearMap.coe_comp, Function.comp_apply,
    LieHom.coe_toLinearMap, LinearMap.add_apply]
  conv_rhs => rw [← h]
  simp only [map_add, LinearMap.add_apply]
  abel

private theorem differential_apply_offBlock_eq_zero {q : ℕ}
    {f : sl (Fin n) ℂ [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] F}
    (hf : f ∈ relativeCochains (lieTensorRepresentation π σ) (specialUnitaryCompactLie n p) q)
    (hε : ∀ r, wedgeOperator
      (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r) f = 0)
    (x : Fin (q + 1) → sl (Fin n) ℂ) (hx : ∀ j, specialUnitaryCompactBlock n p (x j) = 0) :
    chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q f x = 0 := by
  rw [mem_relativeCochains_iff] at hf
  rw [chevalleyEilenbergDifferential_apply]
  have hb : ∀ (j : Fin (q + 1)) (i : Fin q),
      f (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆) = 0 := fun j i =>
    hf.1 _ i (by
      rw [Function.update_self]
      exact bracket_mem_compact_of_offBlock (hx i.castSucc) (hx j))
  simp only [hb, smul_zero, Finset.sum_const_zero, add_zero]
  simp_rw [← sum_laplacianWedgeFamily_apply_offBlock (hx _), Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  rw [← wedgeOperator_apply, hε, zero_apply]

/-- Projection onto the off-block matrices along the compact Lie algebra. -/
def specialUnitaryOffBlockProjection (n p : ℕ) : sl (Fin n) ℂ →ₗ[ℂ] sl (Fin n) ℂ :=
  LinearMap.id - specialUnitaryCompactBlock n p

/-- The relative differential vanishes for equal trace Casimir scalars and
positive forms skew for the signature and compact real forms respectively. -/
theorem specialUnitaryDifferential_eq_zero_of_equal_casimirs
    (b : InnerProductSpace.Core ℂ V) (h : InnerProductSpace.Core ℂ F)
    (hb : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * Langlands.Shimura.signatureMatrix n p +
        Langlands.Shimura.signatureMatrix n p * (X : Matrix (Fin n) (Fin n) ℂ) = 0 →
      ∀ v w : V, b.inner (π X v) w + b.inner v (π X w) = 0)
    (hh : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
      ∀ v w : F, h.inner (σ X v) w + h.inner v (σ X w) = 0)
    (c : ℂ) (hπΩ : slCasimir π = c • 1) (hσΩ : slCasimir σ = c • 1)
    {q : ℕ} {f : sl (Fin n) ℂ [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] F}
    (hf : f ∈ relativeCochains (lieTensorRepresentation π σ) (specialUnitaryCompactLie n p) q) :
    chevalleyEilenbergD (lieTensorRepresentation π σ) q f = 0 := by
  have hΩ : ∀ t, slCasimir (lTensorLieHom V σ) t - slCasimir (rTensorLieHom F π) t = 0 := by
    intro t
    rw [slCasimir_lTensorLieHom, slCasimir_rTensorLieHom, hπΩ, hσΩ, sub_eq_zero]
    simp only [LinearMap.lTensor_smul, LinearMap.rTensor_smul, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.lTensor_id, LinearMap.rTensor_id]
  let g := chevalleyEilenbergD (lieTensorRepresentation π σ) q f
  have hg := chevalleyEilenbergD_mem_relativeCochains _ _ hf
  rw [mem_relativeCochains_iff] at hg
  ext x
  change g x = 0
  let y (j : Fin (q + 1)) := specialUnitaryOffBlockProjection n p (x j)
  have hrepl : ∀ s : Finset (Fin (q + 1)), g (s.piecewise x y) = g y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.piecewise_insert, ← sub_add_cancel (x j) (y j), AlternatingMap.map_update_add]
      have hmem : x j - y j ∈ specialUnitaryCompactLie n p := by
        change x j - (x j - specialUnitaryCompactBlock n p (x j)) ∈ _
        rw [sub_sub_cancel]
        exact specialUnitaryCompactBlock_mem n p _
      have hy : (s.piecewise x y) j = y j := Finset.piecewise_eq_of_notMem _ _ _ hj
      rw [hg.1 _ j (by rw [Function.update_self]; exact hmem), zero_add, ← hy,
        Function.update_eq_self, ih]
  have hy (j : Fin (q + 1)) : specialUnitaryCompactBlock n p (y j) = 0 := by
    change specialUnitaryCompactBlock n p (x j - specialUnitaryCompactBlock n p (x j)) = 0
    rw [map_sub, compactBlock_of_mem (specialUnitaryCompactBlock_mem n p _), sub_self]
  calc
    g x = g y := by simpa using hrepl Finset.univ
    _ = chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q f y :=
      chevalleyEilenbergD_apply _ _ _ _
    _ = 0 := differential_apply_offBlock_eq_zero hf
      (wedge_eq_zero_of_equal_casimirs b h hb hh hΩ hf) y hy

/-- Relative coboundaries vanish for unitarizable special unitary coefficients with the
same Casimir eigenvalue as the finite-dimensional twist. -/
theorem specialUnitaryEqualCasimirCoboundaries : SpecialUnitaryEqualCasimirCoboundariesStatement := by
  intro n p V _ _ ρ π hπ F _ _ _ σ hσ c hπΩ hσΩ q
  obtain ⟨b, hb⟩ := hπ
  obtain ⟨h, hh⟩ := specialLinearUnitaryTrick n σ hσ
  cases q with
  | zero => rfl
  | succ q =>
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨f, hf, he⟩ := hz
    have hd := specialUnitaryDifferential_eq_zero_of_equal_casimirs
      b.toInnerProductCore h hb hh c hπΩ hσΩ hf
    rw [Submodule.mem_bot]
    apply Subtype.ext
    ext x
    calc
      (z : sl (Fin n) ℂ [⋀^Fin (q + 1)]→ₗ[ℂ] V ⊗[ℂ] F) x =
          chevalleyEilenbergDifferential (lieTensorRepresentation π σ) q f x := (congrFun he x).symm
      _ = chevalleyEilenbergD (lieTensorRepresentation π σ) q f x :=
        (chevalleyEilenbergD_apply _ _ _ _).symm
      _ = 0 := by rw [hd, zero_apply]

end Langlands.Archimedean
