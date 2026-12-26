import Langlands.Endoscopy.Real.TemperedParameter.Block
import Langlands.Endoscopy.Real.OrthogonalSectionProof
import Langlands.Endoscopy.Real.RealDiscreteDiscriminantStatement

/-! # Monomial bounded parameters of even special orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Weil.Archimedean Parameter EvenOrthogonal
open scoped _root_.Matrix

namespace EvenMonomial

section Coordinates

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The linear automorphism `e_k ↦ d_k e_{σ k}` of `κ → ℂ`. -/
def monoMap (σ : Equiv.Perm κ) (d : κ → ℂˣ) : (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ) where
  toFun a i := d (σ.symm i) * a (σ.symm i)
  invFun a k := ((d k)⁻¹ : ℂˣ) * a (σ k)
  map_add' a b := by funext i; simp [mul_add]
  map_smul' c a := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv a := by funext k; simp
  right_inv a := by funext i; simp

omit [Fintype κ] [DecidableEq κ] in
theorem monoMap_apply (σ : Equiv.Perm κ) (d : κ → ℂˣ) (a : κ → ℂ) (k : κ) :
    monoMap σ d a (σ k) = d k * a k := by
  change (d (σ.symm (σ k)) : ℂ) * a (σ.symm (σ k)) = _
  rw [Equiv.symm_apply_apply]

omit [Fintype κ] [DecidableEq κ] in
theorem monoMap_one_apply (c : κ → ℂˣ) (a : κ → ℂ) (k : κ) : monoMap 1 c a k = c k * a k :=
  monoMap_apply 1 c a k

omit [Fintype κ] [DecidableEq κ] in
theorem monoMap_mul (σ τ : Equiv.Perm κ) (d e : κ → ℂˣ) :
    monoMap σ d * monoMap τ e = monoMap (σ * τ) (fun k => d (τ k) * e k) := by
  apply LinearEquiv.ext
  intro a
  funext i
  obtain ⟨k, rfl⟩ := (σ * τ).surjective i
  have h := monoMap_apply (σ * τ) (fun k => d (τ k) * e k) a k
  change monoMap σ d (monoMap τ e a) (σ (τ k)) = _
  rw [h, monoMap_apply, monoMap_apply, Units.val_mul, mul_assoc]

/-- The diagonal case is the column action of a diagonal matrix. -/
theorem monoMap_one_eq (c : κ → ℂˣ) :
    ((monoMap 1 c : (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ)) : Module.End ℂ (κ → ℂ)) =
      Matrix.toLin' (Matrix.diagonal fun k => (c k : ℂ)) := by
  apply LinearMap.ext
  intro a
  funext k
  rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  exact monoMap_one_apply c a k

/-- A diagonal matrix acts semisimply, including when entries coincide. -/
theorem isSemisimple_diagonal (c : κ → ℂ) :
    Module.End.IsSemisimple (Matrix.toLin' (Matrix.diagonal c)) := by
  classical
  let S := Finset.univ.image c
  let p : Polynomial ℂ := ∏ z ∈ S, (Polynomial.X - Polynomial.C z)
  have hp : p.Separable := Polynomial.separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h)
  have h (i : κ) : Polynomial.aeval (c i) p = 0 := by
    change Polynomial.aeval (c i) (∏ z ∈ S, (Polynomial.X - Polynomial.C z)) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem c (Finset.mem_univ i))
    simp
  have hM : Polynomial.aeval (Matrix.diagonal c) p = 0 := by
    change Polynomial.aeval (Matrix.diagonalAlgHom ℂ c) p = 0
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi]
    change Matrix.diagonal (fun i => Polynomial.aeval (c i) p) = 0
    simp only [h, Matrix.diagonal_zero]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  change Polynomial.aeval (Matrix.toLinAlgEquiv' (Matrix.diagonal c)) p = 0
  rw [Polynomial.aeval_algHom_apply, hM, map_zero]

/-- The determinant of a monomial automorphism. -/
theorem det_monoMap (σ : Equiv.Perm κ) (d : κ → ℂˣ) :
    (LinearEquiv.det (monoMap σ d) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k, (d k : ℂ) := by
  have hM : LinearMap.toMatrix' ((monoMap σ d : (κ → ℂ) ≃ₗ[ℂ] (κ → ℂ)) : Module.End ℂ (κ → ℂ)) =
      (σ.permMatrix ℂ)ᵀ * Matrix.diagonal (fun k => (d k : ℂ)) := by
    ext i k
    rw [LinearMap.toMatrix'_apply, Matrix.mul_diagonal, Matrix.transpose_apply]
    change (d (σ.symm i) : ℂ) * (Pi.single k (1 : ℂ) : κ → ℂ) (σ.symm i) = _
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Pi.single_apply]
    by_cases h : σ.symm i = k
    · subst h; simp
    · have h' : σ k ≠ i := fun e => h (by rw [← e, Equiv.symm_apply_apply])
      simp [h, h']
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', hM, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_permutation, Matrix.det_diagonal]

/-- The split symmetric form `∑ a_k b_{k̄}` on `κ ⊕ κ`, pairing `inl i` with `inr i`. -/
def splitForm (a b : κ ⊕ κ → ℂ) : ℂ := ∑ k, a k * b k.swap

omit [DecidableEq κ] in
theorem splitForm_monoMap (σ : Equiv.Perm (κ ⊕ κ)) (d : κ ⊕ κ → ℂˣ)
    (hs : ∀ k, σ k.swap = (σ k).swap) (hd : ∀ k, d k * d k.swap = 1) (a b : κ ⊕ κ → ℂ) :
    splitForm (monoMap σ d a) (monoMap σ d b) = splitForm a b := by
  unfold splitForm
  conv_lhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [monoMap_apply, ← hs, monoMap_apply]
  have h : (d k : ℂ) * d k.swap = 1 := by rw [← Units.val_mul, hd, Units.val_one]
  calc (d k : ℂ) * a k * (d k.swap * b k.swap) = ((d k : ℂ) * d k.swap) * (a k * b k.swap) := by
        ring
    _ = _ := by rw [h, one_mul]

end Coordinates

variable (m : ℕ)

/-- Split coordinates on `H^m ⊥ ⟨2,-2⟩`: the middle plane is replaced by the coordinates on
its two isotropic lines `x ± y`. -/
def splitCoord (x : Space m ℂ) : Index m → ℂ
  | .inl none => x (.inl none) + x (.inr none)
  | .inr none => x (.inl none) - x (.inr none)
  | .inl (some l) => x (.inl (some l))
  | .inr (some l) => x (.inr (some l))

/-- The inverse of `splitCoord`. -/
def unsplitCoord (y : Index m → ℂ) : Space m ℂ
  | .inl none => (y (.inl none) + y (.inr none)) / 2
  | .inr none => (y (.inl none) - y (.inr none)) / 2
  | .inl (some l) => y (.inl (some l))
  | .inr (some l) => y (.inr (some l))

/-- The linear change to split coordinates. -/
def toSplit : Space m ℂ ≃ₗ[ℂ] Space m ℂ where
  toFun := splitCoord m
  invFun := unsplitCoord m
  map_add' x y := by
    funext i
    rcases i with (_ | l) | (_ | l) <;> simp only [splitCoord, Pi.add_apply] <;> ring
  map_smul' c x := by
    funext i
    rcases i with (_ | l) | (_ | l) <;>
      simp only [splitCoord, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv x := by
    funext i
    rcases i with (_ | l) | (_ | l) <;> simp only [splitCoord, unsplitCoord] <;> ring
  right_inv y := by
    funext i
    rcases i with (_ | l) | (_ | l) <;> simp only [splitCoord, unsplitCoord] <;> ring

variable {m}

/-- The pairing of `H^m ⊥ ⟨2,-2⟩` is the split form in split coordinates. -/
theorem pairing_eq (v w : Space m ℂ) :
    pairing m (1 : ℂˣ) v w = splitForm (toSplit m v) (toSplit m w) := by
  unfold splitForm
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  change _ = splitCoord m v (.inl none) * splitCoord m w (.inr none) +
    ∑ l : Fin m, splitCoord m v (.inl (some l)) * splitCoord m w (.inr (some l)) +
    (splitCoord m v (.inr none) * splitCoord m w (.inl none) +
    ∑ l : Fin m, splitCoord m v (.inr (some l)) * splitCoord m w (.inl (some l)))
  simp only [pairing, splitCoord, Units.val_one, Finset.sum_add_distrib]
  ring

/-- Matrices in the basis `orthogonalBasis m`, on all linear automorphisms. -/
def glEquiv (m : ℕ) : (Space m ℂ ≃ₗ[ℂ] Space m ℂ) ≃* ComplexGL (2 * (m + 1)) :=
  ((Matrix.GeneralLinearGroup.toLin' (orthogonalBasis m)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Space m ℂ))).symm

theorem orthogonalGL_eq (g : full m (1 : ℂˣ)) : orthogonalGL m g = glEquiv m g.val := rfl

theorem glEquiv_equivFun (f : Space m ℂ ≃ₗ[ℂ] Space m ℂ) (v : Space m ℂ) :
    (orthogonalBasis m).equivFun (f v) = (glEquiv m f).val *ᵥ (orthogonalBasis m).equivFun v := by
  have hM : (Matrix.GeneralLinearGroup.toLin' (orthogonalBasis m) (glEquiv m f)).toLinearEquiv =
      f :=
    ((Matrix.GeneralLinearGroup.toLin' (orthogonalBasis m)).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Space m ℂ))).apply_symm_apply f
  conv_lhs => rw [← hM]
  rw [Matrix.GeneralLinearGroup.toLin'_apply, Fintype.linearCombination_apply,
    ← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.equivFun_apply]

theorem glEquiv_apply (f : Space m ℂ ≃ₗ[ℂ] Space m ℂ) (i k : Fin (2 * (m + 1))) :
    (glEquiv m f).val i k = (orthogonalBasis m).equivFun (f (orthogonalBasis m k)) i := by
  rw [glEquiv_equivFun]
  have he : (orthogonalBasis m).equivFun (orthogonalBasis m k) = Pi.single k 1 := by
    funext l
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    by_cases h : l = k
    · simp [h]
    · simp [h, Ne.symm h]
  rw [he, Matrix.mulVec_single_one]
  rfl

theorem isSemisimple_glEquiv (f : Space m ℂ ≃ₗ[ℂ] Space m ℂ) :
    Module.End.IsSemisimple (Matrix.toLin' (glEquiv m f).val) ↔
      Module.End.IsSemisimple (f : Module.End ℂ (Space m ℂ)) :=
  (LinearEquiv.isSemisimple_iff _ _ (orthogonalBasis m).equivFun
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Matrix.toLin'_apply]
      exact glEquiv_equivFun f v)).symm

theorem continuous_glEquiv {X : Type*} [TopologicalSpace X] (f : X → Space m ℂ ≃ₗ[ℂ] Space m ℂ)
    (hf : ∀ v, Continuous fun x => f x v) (hf' : ∀ v, Continuous fun x => (f x)⁻¹ v) :
    Continuous fun x => glEquiv m (f x) := by
  have hb : Continuous (orthogonalBasis m).equivFun :=
    LinearMap.continuous_of_finiteDimensional (orthogonalBasis m).equivFun.toLinearMap
  have hv (g : X → Space m ℂ ≃ₗ[ℂ] Space m ℂ) (hg : ∀ v, Continuous fun x => g x v) :
      Continuous fun x => (glEquiv m (g x)).val := by
    refine continuous_matrix fun i k => ?_
    simp only [glEquiv_apply]
    exact (continuous_apply i).comp (hb.comp (hg _))
  refine Units.continuous_iff.mpr ⟨hv f hf, ?_⟩
  have e : (fun x => ((glEquiv m (f x))⁻¹ : ComplexGL _).val) =
      fun x => (glEquiv m (f x)⁻¹).val := by
    funext x; rw [map_inv]
  rw [e]
  exact hv _ hf'

end EvenMonomial

open EvenMonomial

/-- Monomial data for the standard orthogonal image in split coordinates on `ι ⊕ ι`, with
`inl i` paired to `inr i`. They give unitary characters `χ k` of `ℂˣ` on the lines and the
monomial image `e_k ↦ d_k e_{σ k}` of `j`, preserving the split form. -/
structure EvenDatum (ι : Type*) [Fintype ι] [DecidableEq ι] where
  χ : ι ⊕ ι → (ComplexWeil →ₜ* ℂˣ)
  σ : Equiv.Perm (ι ⊕ ι)
  d : ι ⊕ ι → ℂˣ
  swap : ∀ k, σ k.swap = (σ k).swap
  dual : ∀ k z, χ k.swap z = (χ k z)⁻¹
  conj : ∀ k z, χ (σ k) (star z) = χ k z
  invol : ∀ k, σ (σ k) = k
  sq : ∀ k, d (σ k) * d k = χ k (-1)
  form : ∀ k, d k * d k.swap = 1
  unit : ∀ k z, ‖(χ k z : ℂ)‖ = 1

namespace EvenDatum

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : EvenDatum ι)

/-- The determinant `sgn(σ) ∏ d_k` of the image of `j`. -/
def jDet : ℂ := ((Equiv.Perm.sign D.σ : ℤ) : ℂ) * ∏ k, (D.d k : ℂ)

/-- The restriction to `ℂˣ`: `z ↦ diag(χ_k(z))`. -/
def complex : ComplexWeil →* ((ι ⊕ ι → ℂ) ≃ₗ[ℂ] (ι ⊕ ι → ℂ)) where
  toFun z := monoMap 1 (fun k => D.χ k z)
  map_one' := by
    apply LinearEquiv.ext
    intro a
    funext k
    rw [monoMap_one_apply, map_one, Units.val_one, one_mul]
    rfl
  map_mul' z w := by
    rw [monoMap_mul, mul_one]
    congr 1
    funext k
    rw [Equiv.Perm.one_apply, map_mul]

theorem complex_eq (z : ComplexWeil) : D.complex z = monoMap 1 (fun k => D.χ k z) := rfl

theorem complex_apply (z : ComplexWeil) (a : ι ⊕ ι → ℂ) (k : ι ⊕ ι) :
    D.complex z a k = D.χ k z * a k :=
  monoMap_one_apply _ a k

/-- The image of `j`. -/
def jMap : (ι ⊕ ι → ℂ) ≃ₗ[ℂ] (ι ⊕ ι → ℂ) := monoMap D.σ D.d

theorem jMap_eq : D.jMap = monoMap D.σ D.d := rfl

theorem jMap_conj (z : ComplexWeil) : D.jMap * D.complex z = D.complex (star z) * D.jMap := by
  rw [jMap_eq, complex_eq, complex_eq, monoMap_mul, monoMap_mul, mul_one, one_mul]
  congr 1
  funext k
  rw [Equiv.Perm.one_apply, D.conj, mul_comm]

theorem jMap_sq : D.jMap * D.jMap = D.complex (-1) := by
  rw [jMap_eq, complex_eq, monoMap_mul, show D.σ * D.σ = 1 from Equiv.ext D.invol]
  congr 1
  funext k
  exact D.sq k

/-- The monomial representation of `W_ℝ` in split coordinates. -/
def coord : RealWeil →* ((ι ⊕ ι → ℂ) ≃ₗ[ℂ] (ι ⊕ ι → ℂ)) :=
  weilLift D.complex D.jMap D.jMap_conj D.jMap_sq

theorem coord_apply (w : RealWeil) :
    D.coord w = D.complex w.complexPart * (if w.parity then D.jMap else 1) := rfl

theorem coord_ofComplex (z : ComplexWeil) : D.coord (RealWeil.ofComplex z) = D.complex z :=
  weilLift_ofComplex _ _ _ _ z

theorem splitForm_coord (w : RealWeil) (a b : ι ⊕ ι → ℂ) :
    splitForm (D.coord w a) (D.coord w b) = splitForm a b := by
  have hc (z : ComplexWeil) (a b : ι ⊕ ι → ℂ) :
      splitForm (D.complex z a) (D.complex z b) = splitForm a b := by
    refine splitForm_monoMap 1 _ (fun _ => rfl) (fun k => ?_) a b
    rw [D.dual, mul_inv_cancel]
  have hj (a b : ι ⊕ ι → ℂ) : splitForm (D.jMap a) (D.jMap b) = splitForm a b :=
    splitForm_monoMap D.σ D.d D.swap D.form a b
  rw [coord_apply]
  change splitForm (D.complex _ ((if w.parity then D.jMap else 1) a))
    (D.complex _ ((if w.parity then D.jMap else 1) b)) = _
  rw [hc]
  cases w.parity
  · rfl
  · exact hj a b

theorem prod_χ (z : ComplexWeil) : ∏ k, (D.χ k z : ℂ) = 1 := by
  rw [Fintype.prod_sum_type]
  have h (i : ι) : (D.χ (.inr i) z : ℂ) = (D.χ (.inl i) z : ℂ)⁻¹ := by
    rw [show (Sum.inr i : ι ⊕ ι) = (Sum.inl i).swap from rfl, D.dual, Units.val_inv_eq_inv_val]
  simp only [h, Finset.prod_inv_distrib]
  exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => (D.χ (.inl i) z).ne_zero)

theorem det_coord (w : RealWeil) :
    (LinearEquiv.det (D.coord w) : ℂ) = if w.parity then D.jDet else 1 := by
  rw [coord_apply, map_mul, Units.val_mul]
  have hc : (LinearEquiv.det (D.complex w.complexPart) : ℂ) = 1 := by
    rw [complex_eq, det_monoMap, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, D.prod_χ]
  rw [hc, one_mul]
  cases w.parity
  · simp
  · exact det_monoMap D.σ D.d

end General

section Orthogonal

variable {m : ℕ} (D : EvenDatum (Half m))

/-- The orthogonal representation on `H^m ⊥ ⟨2,-2⟩`: the monomial action in split
coordinates. -/
def orthoMap : RealWeil →* (Space m ℂ ≃ₗ[ℂ] Space m ℂ) :=
  (MulAut.conj (toSplit m)⁻¹).toMonoidHom.comp D.coord

theorem orthoMap_apply (w : RealWeil) :
    D.orthoMap w = (toSplit m)⁻¹ * D.coord w * toSplit m := by
  change (toSplit m)⁻¹ * D.coord w * (toSplit m)⁻¹⁻¹ = _
  rw [inv_inv]

theorem toSplit_orthoMap (w : RealWeil) (v : Space m ℂ) :
    toSplit m (D.orthoMap w v) = D.coord w (toSplit m v) := by
  rw [orthoMap_apply]
  exact LinearEquiv.apply_symm_apply (toSplit m) _

theorem orthoMap_mem (w : RealWeil) : D.orthoMap w ∈ full m (1 : ℂˣ) := by
  intro v v'
  change pairing m (1 : ℂˣ) (D.orthoMap w v) (D.orthoMap w v') = pairing m (1 : ℂˣ) v v'
  rw [pairing_eq, pairing_eq, toSplit_orthoMap, toSplit_orthoMap, D.splitForm_coord]

/-- The orthogonal representation as a homomorphism into `O_{2(m+1)}(ℂ)`. -/
def orthoFull : RealWeil →* full m (1 : ℂˣ) := D.orthoMap.codRestrict _ D.orthoMap_mem

theorem orthoFull_val (w : RealWeil) : (D.orthoFull w).val = D.orthoMap w := rfl

theorem det_orthoFull (w : RealWeil) :
    (EvenOrthogonal.det m (1 : ℂˣ) (D.orthoFull w) : ℂ) = if w.parity then D.jDet else 1 := by
  change (LinearEquiv.det (D.orthoMap w) : ℂ) = _
  rw [orthoMap_apply, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul,
    det_coord]

theorem realDiscriminant_ofComplex {δ : ℝˣ} {r : ℂ} (hr : r ^ 2 = algebraMap ℝ ℂ δ.val)
    (z : ComplexWeil) : realDiscriminant δ r hr (RealWeil.ofComplex z) = 1 := by
  change discrSign δ r hr (RealWeil.toGalois (RealWeil.ofComplex z)) = 1
  rw [RealWeil.toGalois_ofComplex, map_one]

theorem det_eq {δ : ℝˣ} {r : ℂ} {hr : r ^ 2 = algebraMap ℝ ℂ δ.val}
    (hdet : D.jDet = ((realDiscriminant δ r hr RealWeil.j : ℤ) : ℂ)) (w : RealWeil) :
    (EvenOrthogonal.det m (1 : ℂˣ) (D.orthoFull w)).val =
      ((realDiscriminant δ r hr w : ℤ) : ℂ) := by
  rw [det_orthoFull]
  cases hw : w.parity
  · rw [eq_ofComplex w hw, realDiscriminant_ofComplex]
    simp
  · rw [eq_ofComplex_mul_j w hw, map_mul, realDiscriminant_ofComplex, one_mul, hdet]
    simp

/-- The section with a prescribed orthogonal image, from the comparison of the two
realizations of the even orthogonal L-group. -/
def sectionOfImage {χ : RealWeil →* ℤˣ} (ρ : OrthogonalImage m χ) : OrthogonalSection m χ :=
  (Classical.choose ((orthogonalSection.{0}) m χ).1).symm ρ

theorem toFull_sectionOfImage {χ : RealWeil →* ℤˣ} (ρ : OrthogonalImage m χ) :
    (sectionOfImage ρ).toFull = ρ.val := by
  have h := Classical.choose_spec ((orthogonalSection.{0}) m χ).1 (sectionOfImage ρ)
  rw [sectionOfImage, Equiv.apply_symm_apply] at h
  exact h.symm

/-- The standard image in `GL_{2(m+1)}(ℂ)`. -/
def toGL : RealWeil →* ComplexGL (2 * (m + 1)) := (orthogonalGL m).comp D.orthoFull

theorem toGL_apply (w : RealWeil) : D.toGL w = glEquiv m (D.orthoMap w) := rfl

theorem isL : IsL (k := .archimedean) (W := RealWeil) D.toGL := by
  refine ⟨?_, ?_, ?_⟩
  · apply semisimpleOnWeil_of_complex
    intro z
    rw [toGL_apply, isSemisimple_glEquiv, orthoMap_apply, coord_ofComplex]
    refine (LinearEquiv.isSemisimple_iff
      (((toSplit m)⁻¹ * D.complex z * toSplit m : Space m ℂ ≃ₗ[ℂ] Space m ℂ) :
        Module.End ℂ (Space m ℂ))
      (D.complex z : Module.End ℂ (Half m ⊕ Half m → ℂ)) (toSplit m)
      (LinearMap.ext fun v => ?_)).mpr ?_
    · change toSplit m ((toSplit m).symm (D.complex z (toSplit m v))) = D.complex z (toSplit m v)
      exact LinearEquiv.apply_symm_apply _ _
    · rw [complex_eq, monoMap_one_eq]
      exact isSemisimple_diagonal _
  · apply continuous_of_complex
    have hv (z₀ : ComplexWeil → ComplexWeil) (hz : Continuous z₀) (v : Space m ℂ) :
        Continuous fun z => D.orthoMap (RealWeil.ofComplex (z₀ z)) v := by
      have hs : Continuous (toSplit m).symm :=
        LinearMap.continuous_of_finiteDimensional (toSplit m).symm.toLinearMap
      have e : (fun z => D.orthoMap (RealWeil.ofComplex (z₀ z)) v) =
          fun z => (toSplit m).symm (D.complex (z₀ z) (toSplit m v)) := by
        funext z
        rw [orthoMap_apply, coord_ofComplex]
        rfl
      rw [e]
      refine hs.comp (continuous_pi fun k => ?_)
      simp only [complex_apply]
      exact (Units.continuous_val.comp ((D.χ k).continuous.comp hz)).mul continuous_const
    change Continuous fun z => glEquiv m (D.orthoMap (RealWeil.ofComplex z))
    refine continuous_glEquiv _ (hv id continuous_id) fun v => ?_
    have e : (fun z => (D.orthoMap (RealWeil.ofComplex z))⁻¹ v) =
        fun z => D.orthoMap (RealWeil.ofComplex z⁻¹) v := by
      funext z
      rw [map_inv, map_inv]
    rw [e]
    exact hv _ continuous_inv v
  · intro i k
    refine ⟨MvPolynomial.C ((D.toGL 1).val i k), fun _ => ?_⟩
    rw [MvPolynomial.eval_C]
    rfl

theorem bounded : BoundedOnWeil D.toGL := by
  apply boundedOnWeil_of_complex
  let T : (Half m ⊕ Half m → Circle) → ComplexGL (2 * (m + 1)) := fun t =>
    glEquiv m ((toSplit m)⁻¹ * monoMap 1 (fun k => Circle.toUnits (t k)) * toSplit m)
  have hT : Continuous T := by
    have hs : Continuous (toSplit m).symm :=
      LinearMap.continuous_of_finiteDimensional (toSplit m).symm.toLinearMap
    have hv (g : (Half m ⊕ Half m → Circle) → (Half m ⊕ Half m → Circle)) (hg : Continuous g)
        (v : Space m ℂ) : Continuous fun t =>
          ((toSplit m)⁻¹ * monoMap 1 (fun k => Circle.toUnits (g t k)) * toSplit m) v := by
      change Continuous fun t => (toSplit m).symm
        (monoMap 1 (fun k => Circle.toUnits (g t k)) (toSplit m v))
      refine hs.comp (continuous_pi fun k => ?_)
      simp only [monoMap_one_apply]
      exact ((continuous_subtype_val.comp (continuous_apply k)).comp hg).mul continuous_const
    refine continuous_glEquiv _ (hv id continuous_id) fun v => ?_
    have e : (fun (t : Half m ⊕ Half m → Circle) =>
          ((toSplit m)⁻¹ * monoMap 1 (fun k => Circle.toUnits (t k)) * toSplit m)⁻¹ v) =
        fun (t : Half m ⊕ Half m → Circle) =>
          ((toSplit m)⁻¹ * monoMap 1 (fun k => Circle.toUnits ((t⁻¹) k)) * toSplit m) v := by
      funext t
      congr 1
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
      congr 2
      rw [inv_eq_iff_mul_eq_one, monoMap_mul, mul_one]
      apply LinearEquiv.ext
      intro a
      funext k
      rw [monoMap_one_apply]
      simp [Equiv.Perm.one_apply]
    rw [e]
    exact hv _ continuous_inv v
  have hK : IsCompact (Set.range T) := isCompact_range hT
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨z, rfl⟩
  refine ⟨fun k => ⟨(D.χ k z : ℂ), mem_sphere_zero_iff_norm.mpr (D.unit k z)⟩, ?_⟩
  change glEquiv m _ = glEquiv m (D.orthoMap (RealWeil.ofComplex z))
  rw [orthoMap_apply, coord_ofComplex, complex_eq]
  exact congrArg (fun c => glEquiv m ((toSplit m)⁻¹ * monoMap 1 c * toSplit m))
    (funext fun k => Units.ext rfl)

/-- The section of `^L G` for `G = SO_{2(m+1)}` with middle plane `⟨2,-2δ⟩`, when the
determinant of the image of `j` is the discriminant sign. -/
def toSection {δ : ℝˣ} {r : ℂ} {hr : r ^ 2 = algebraMap ℝ ℂ δ.val}
    (hdet : D.jDet = ((realDiscriminant δ r hr RealWeil.j : ℤ) : ℂ)) :
    (StandardClassical.evenSO m δ r hr).Section :=
  sectionOfImage ⟨D.orthoFull, D.det_eq hdet⟩

theorem image_toSection {δ : ℝˣ} {r : ℂ} {hr : r ^ 2 = algebraMap ℝ ℂ δ.val}
    (hdet : D.jDet = ((realDiscriminant δ r hr RealWeil.j : ℤ) : ℂ)) :
    StandardClassical.image (D.toSection hdet) = D.toGL := by
  change (orthogonalGL m).comp (sectionOfImage _).toFull = _
  rw [toFull_sectionOfImage]
  rfl

/-- The bounded parameter of an even orthogonal monomial datum. -/
def toParameter {δ : ℝˣ} {r : ℂ} {hr : r ^ 2 = algebraMap ℝ ℂ δ.val}
    (hdet : D.jDet = ((realDiscriminant δ r hr RealWeil.j : ℤ) : ℂ)) :
    StandardParameter (.evenSO m δ r hr) where
  sectionMap := D.toSection hdet
  admissible := by rw [image_toSection]; exact D.isL
  bounded := by rw [image_toSection]; exact D.bounded

end Orthogonal

section Regrouping

/-- Regrouping `(ι ⊕ κ) ⊕ (ι ⊕ κ) ≃ (ι ⊕ ι) ⊕ (κ ⊕ κ)`. -/
def appendEquiv (ι κ : Type*) : (ι ⊕ κ) ⊕ (ι ⊕ κ) ≃ (ι ⊕ ι) ⊕ (κ ⊕ κ) where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr j) => .inr (.inr j)
  invFun := Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr)
  left_inv x := by rcases x with (_ | _) | (_ | _) <;> rfl
  right_inv x := by rcases x with (_ | _) | (_ | _) <;> rfl

theorem appendEquiv_swap {ι κ : Type*} (x : (ι ⊕ κ) ⊕ (ι ⊕ κ)) :
    appendEquiv ι κ x.swap = Sum.map Sum.swap Sum.swap (appendEquiv ι κ x) := by
  rcases x with (_ | _) | (_ | _) <;> rfl

/-- Regrouping `(α × β) ⊕ (α × β) ≃ α × (β ⊕ β)`. -/
def familyEquiv (α β : Type*) : (α × β) ⊕ (α × β) ≃ α × (β ⊕ β) where
  toFun := Sum.elim (fun p => (p.1, .inl p.2)) (fun p => (p.1, .inr p.2))
  invFun p := Sum.map (Prod.mk p.1) (Prod.mk p.1) p.2
  left_inv x := by rcases x with _ | _ <;> rfl
  right_inv p := by rcases p with ⟨_, _ | _⟩ <;> rfl

theorem familyEquiv_swap {α β : Type*} (x : (α × β) ⊕ (α × β)) :
    familyEquiv α β x.swap = ((familyEquiv α β x).1, (familyEquiv α β x).2.swap) := by
  rcases x with _ | _ <;> rfl

theorem sumCongr_swap {ι κ : Type*} (e : κ ≃ ι) (x : κ ⊕ κ) :
    Equiv.sumCongr e e x.swap = (Equiv.sumCongr e e x).swap := by
  rcases x with _ | _ <;> rfl

theorem apply_permCongr {α β : Type*} (f : α ≃ β) (p : Equiv.Perm β) (x : α) :
    f (f.symm.permCongr p x) = p (f x) :=
  Equiv.apply_symm_apply _ _

theorem sign_sumComm_unit : Equiv.Perm.sign (Equiv.sumComm Unit Unit) = -1 := by
  have h : Equiv.sumComm Unit Unit = Equiv.swap (Sum.inl ()) (Sum.inr ()) := by
    ext x
    rcases x with ⟨⟩ | ⟨⟩
    · exact (Equiv.swap_apply_left _ _).symm
    · exact (Equiv.swap_apply_right _ _).symm
  rw [h, Equiv.Perm.sign_swap Sum.inl_ne_inr]

end Regrouping

section Blocks

/-- The orthogonal block `Ind_{W_ℂ}^{W_ℝ} (z/|z|)^k` for even `k`, in split coordinates: the
characters `(z/|z|)^{±k}` on its two isotropic lines, exchanged by `j`. -/
def cross (k : ℤ) (hk : Even k) : EvenDatum Unit where
  χ := Sum.elim (fun _ => UnitChar.angular k) (fun _ => UnitChar.angular (-k))
  σ := Equiv.sumComm Unit Unit
  d _ := 1
  swap x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  dual x z := by
    rcases x with ⟨⟩ | ⟨⟩
    · exact UnitChar.angular_neg k z
    · show UnitChar.angular k z = (UnitChar.angular (-k) z)⁻¹
      rw [UnitChar.angular_neg, inv_inv]
  conj x z := by
    rcases x with ⟨⟩ | ⟨⟩
    · show UnitChar.angular (-k) (star z) = UnitChar.angular k z
      rw [UnitChar.angular_neg, UnitChar.angular_star, inv_inv]
    · show UnitChar.angular k (star z) = UnitChar.angular (-k) z
      rw [UnitChar.angular_star, UnitChar.angular_neg]
  invol x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  sq x := by
    rcases x with ⟨⟩ | ⟨⟩
    · show (1 : ℂˣ) * 1 = UnitChar.angular k (-1)
      rw [UnitChar.angular_neg_one, hk.neg_one_zpow, one_mul]
    · show (1 : ℂˣ) * 1 = UnitChar.angular (-k) (-1)
      rw [UnitChar.angular_neg_one, hk.neg.neg_one_zpow, one_mul]
  form _ := mul_one 1
  unit x z := by
    rcases x with ⟨⟩ | ⟨⟩
    · exact UnitChar.angular_unit k z
    · exact UnitChar.angular_unit (-k) z

theorem jDet_cross (k : ℤ) (hk : Even k) : (cross k hk).jDet = -1 := by
  change ((Equiv.Perm.sign (Equiv.sumComm Unit Unit) : ℤ) : ℂ) *
      ∏ _x : Unit ⊕ Unit, ((1 : ℂˣ) : ℂ) = -1
  rw [sign_sumComm_unit]
  simp

/-- A bounded representation `ψ` of `W_ℝ` together with its dual `ψ^∨`, on the two halves of
the split coordinates: the image of the Levi embedding of `GL_s(ℂ)` into the even orthogonal
group. -/
def ofGL {s : ℕ} (E : GLDatum s) : EvenDatum (Fin s) where
  χ := Sum.elim E.ψ fun i => (E.ψ i)⁻¹
  σ := Equiv.sumCongr E.π E.π
  d := Sum.elim E.f fun i => (E.f i)⁻¹
  swap x := by rcases x with _ | _ <;> rfl
  dual x z := by
    rcases x with i | i
    · rfl
    · exact (inv_inv (E.ψ i z)).symm
  conj x z := by
    rcases x with i | i
    · exact E.conj i z
    · exact congrArg (·⁻¹) (E.conj i z)
  invol x := by
    rcases x with i | i
    · exact congrArg Sum.inl (E.invol i)
    · exact congrArg Sum.inr (E.invol i)
  sq x := by
    rcases x with i | i
    · exact E.sq i
    · show (E.f (E.π i))⁻¹ * (E.f i)⁻¹ = (E.ψ i (-1))⁻¹
      rw [← E.sq i, mul_inv]
  form x := by
    rcases x with i | i
    · exact mul_inv_cancel (E.f i)
    · exact inv_mul_cancel (E.f i)
  unit x z := by
    rcases x with i | i
    · exact E.unit i z
    · show ‖(((E.ψ i z)⁻¹ : ℂˣ) : ℂ)‖ = 1
      rw [Units.val_inv_eq_inv_val, norm_inv, E.unit, inv_one]

theorem jDet_ofGL {s : ℕ} (E : GLDatum s) : (ofGL E).jDet = 1 := by
  change ((Equiv.Perm.sign (Equiv.sumCongr E.π E.π) : ℤ) : ℂ) *
      ∏ x, ((Sum.elim E.f (fun i => (E.f i)⁻¹) x : ℂˣ) : ℂ) = 1
  rw [Equiv.Perm.sign_sumCongr, Int.units_mul_self, Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  simp

end Blocks

section Sum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The permutation of `append`. -/
def appendPerm (D : EvenDatum ι) (E : EvenDatum κ) : Equiv.Perm ((ι ⊕ κ) ⊕ (ι ⊕ κ)) :=
  (appendEquiv ι κ).symm.permCongr (Equiv.sumCongr D.σ E.σ)

theorem appendEquiv_appendPerm (D : EvenDatum ι) (E : EvenDatum κ) (x : (ι ⊕ κ) ⊕ (ι ⊕ κ)) :
    appendEquiv ι κ (appendPerm D E x) = Equiv.sumCongr D.σ E.σ (appendEquiv ι κ x) :=
  apply_permCongr _ _ _

/-- The orthogonal direct sum of two data. -/
def append (D : EvenDatum ι) (E : EvenDatum κ) : EvenDatum (ι ⊕ κ) where
  χ x := Sum.elim D.χ E.χ (appendEquiv ι κ x)
  σ := appendPerm D E
  d x := Sum.elim D.d E.d (appendEquiv ι κ x)
  swap x := by
    apply (appendEquiv ι κ).injective
    rw [appendEquiv_appendPerm, appendEquiv_swap, appendEquiv_swap, appendEquiv_appendPerm]
    cases appendEquiv ι κ x with
    | inl y => exact congrArg Sum.inl (D.swap y)
    | inr y => exact congrArg Sum.inr (E.swap y)
  dual x z := by
    show Sum.elim D.χ E.χ (appendEquiv ι κ x.swap) z =
      (Sum.elim D.χ E.χ (appendEquiv ι κ x) z)⁻¹
    rw [appendEquiv_swap]
    cases appendEquiv ι κ x with
    | inl y => exact D.dual y z
    | inr y => exact E.dual y z
  conj x z := by
    show Sum.elim D.χ E.χ (appendEquiv ι κ (appendPerm D E x)) (star z) =
      Sum.elim D.χ E.χ (appendEquiv ι κ x) z
    rw [appendEquiv_appendPerm]
    cases appendEquiv ι κ x with
    | inl y => exact D.conj y z
    | inr y => exact E.conj y z
  invol x := by
    apply (appendEquiv ι κ).injective
    rw [appendEquiv_appendPerm, appendEquiv_appendPerm]
    cases appendEquiv ι κ x with
    | inl y => exact congrArg Sum.inl (D.invol y)
    | inr y => exact congrArg Sum.inr (E.invol y)
  sq x := by
    show Sum.elim D.d E.d (appendEquiv ι κ (appendPerm D E x)) *
        Sum.elim D.d E.d (appendEquiv ι κ x) = Sum.elim D.χ E.χ (appendEquiv ι κ x) (-1)
    rw [appendEquiv_appendPerm]
    cases appendEquiv ι κ x with
    | inl y => exact D.sq y
    | inr y => exact E.sq y
  form x := by
    show Sum.elim D.d E.d (appendEquiv ι κ x) * Sum.elim D.d E.d (appendEquiv ι κ x.swap) = 1
    rw [appendEquiv_swap]
    cases appendEquiv ι κ x with
    | inl y => exact D.form y
    | inr y => exact E.form y
  unit x z := by
    show ‖(Sum.elim D.χ E.χ (appendEquiv ι κ x) z : ℂ)‖ = 1
    cases appendEquiv ι κ x with
    | inl y => exact D.unit y z
    | inr y => exact E.unit y z

theorem jDet_append (D : EvenDatum ι) (E : EvenDatum κ) :
    (append D E).jDet = D.jDet * E.jDet := by
  have hs : Equiv.Perm.sign (append D E).σ = Equiv.Perm.sign D.σ * Equiv.Perm.sign E.σ := by
    change Equiv.Perm.sign ((appendEquiv ι κ).symm.permCongr (Equiv.sumCongr D.σ E.σ)) = _
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  have hp : ∏ x, ((append D E).d x : ℂ) = (∏ k, (D.d k : ℂ)) * ∏ k, (E.d k : ℂ) :=
    (Equiv.prod_comp (appendEquiv ι κ) (fun y => ((Sum.elim D.d E.d y : ℂˣ) : ℂ))).trans
      (Fintype.prod_sum_type _)
  rw [jDet, jDet, jDet, hs, hp, Units.val_mul, Int.cast_mul]
  ring

/-- Transport along `e : κ ≃ ι` applied to both halves of the split coordinates. -/
def reindex (e : κ ≃ ι) (D : EvenDatum ι) : EvenDatum κ where
  χ x := D.χ (Equiv.sumCongr e e x)
  σ := (Equiv.sumCongr e e).symm.permCongr D.σ
  d x := D.d (Equiv.sumCongr e e x)
  swap x := by
    apply (Equiv.sumCongr e e).injective
    rw [apply_permCongr, sumCongr_swap, sumCongr_swap, apply_permCongr, D.swap]
  dual x z := by
    show D.χ (Equiv.sumCongr e e x.swap) z = (D.χ (Equiv.sumCongr e e x) z)⁻¹
    rw [sumCongr_swap]
    exact D.dual _ z
  conj x z := by
    show D.χ (Equiv.sumCongr e e ((Equiv.sumCongr e e).symm.permCongr D.σ x)) (star z) =
      D.χ (Equiv.sumCongr e e x) z
    rw [apply_permCongr]
    exact D.conj _ z
  invol x := by
    apply (Equiv.sumCongr e e).injective
    rw [apply_permCongr, apply_permCongr, D.invol]
  sq x := by
    show D.d (Equiv.sumCongr e e ((Equiv.sumCongr e e).symm.permCongr D.σ x)) *
        D.d (Equiv.sumCongr e e x) = D.χ (Equiv.sumCongr e e x) (-1)
    rw [apply_permCongr]
    exact D.sq _
  form x := by
    show D.d (Equiv.sumCongr e e x) * D.d (Equiv.sumCongr e e x.swap) = 1
    rw [sumCongr_swap]
    exact D.form _
  unit x z := D.unit _ z

theorem jDet_reindex (e : κ ≃ ι) (D : EvenDatum ι) : (D.reindex e).jDet = D.jDet := by
  change ((Equiv.Perm.sign ((Equiv.sumCongr e e).symm.permCongr D.σ) : ℤ) : ℂ) *
      ∏ x, (D.d (Equiv.sumCongr e e x) : ℂ) = ((Equiv.Perm.sign D.σ : ℤ) : ℂ) * ∏ k, (D.d k : ℂ)
  rw [Equiv.Perm.sign_permCongr, Equiv.prod_comp (Equiv.sumCongr e e) (fun y => (D.d y : ℂ))]

end Sum

section Family

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The permutation of `family`. -/
def familyPerm (D : α → EvenDatum β) : Equiv.Perm ((α × β) ⊕ (α × β)) :=
  (familyEquiv α β).symm.permCongr (Equiv.prodCongrRight fun a => (D a).σ)

omit [Fintype α] [DecidableEq α] in
theorem familyEquiv_familyPerm (D : α → EvenDatum β) (x : (α × β) ⊕ (α × β)) :
    familyEquiv α β (familyPerm D x) =
      ((familyEquiv α β x).1, (D (familyEquiv α β x).1).σ (familyEquiv α β x).2) :=
  apply_permCongr _ _ _

/-- The orthogonal direct sum of a finite family of data. -/
def family (D : α → EvenDatum β) : EvenDatum (α × β) where
  χ x := (D (familyEquiv α β x).1).χ (familyEquiv α β x).2
  σ := familyPerm D
  d x := (D (familyEquiv α β x).1).d (familyEquiv α β x).2
  swap x := by
    apply (familyEquiv α β).injective
    rw [familyEquiv_familyPerm, familyEquiv_swap, familyEquiv_swap, familyEquiv_familyPerm]
    exact Prod.ext rfl ((D (familyEquiv α β x).1).swap (familyEquiv α β x).2)
  dual x z := by
    show (D (familyEquiv α β x.swap).1).χ (familyEquiv α β x.swap).2 z =
      ((D (familyEquiv α β x).1).χ (familyEquiv α β x).2 z)⁻¹
    rw [familyEquiv_swap]
    exact (D (familyEquiv α β x).1).dual (familyEquiv α β x).2 z
  conj x z := by
    show (D (familyEquiv α β (familyPerm D x)).1).χ (familyEquiv α β (familyPerm D x)).2
        (star z) = (D (familyEquiv α β x).1).χ (familyEquiv α β x).2 z
    rw [familyEquiv_familyPerm]
    exact (D (familyEquiv α β x).1).conj (familyEquiv α β x).2 z
  invol x := by
    apply (familyEquiv α β).injective
    rw [familyEquiv_familyPerm, familyEquiv_familyPerm]
    exact Prod.ext rfl ((D (familyEquiv α β x).1).invol (familyEquiv α β x).2)
  sq x := by
    show (D (familyEquiv α β (familyPerm D x)).1).d (familyEquiv α β (familyPerm D x)).2 *
        (D (familyEquiv α β x).1).d (familyEquiv α β x).2 =
      (D (familyEquiv α β x).1).χ (familyEquiv α β x).2 (-1)
    rw [familyEquiv_familyPerm]
    exact (D (familyEquiv α β x).1).sq (familyEquiv α β x).2
  form x := by
    show (D (familyEquiv α β x).1).d (familyEquiv α β x).2 *
        (D (familyEquiv α β x.swap).1).d (familyEquiv α β x.swap).2 = 1
    rw [familyEquiv_swap]
    exact (D (familyEquiv α β x).1).form (familyEquiv α β x).2
  unit x z := (D (familyEquiv α β x).1).unit (familyEquiv α β x).2 z

theorem jDet_family (D : α → EvenDatum β) : (family D).jDet = ∏ a, (D a).jDet := by
  have hs : ((Equiv.Perm.sign (family D).σ : ℤ) : ℂ) =
      ∏ a, ((Equiv.Perm.sign (D a).σ : ℤ) : ℂ) := by
    change ((Equiv.Perm.sign ((familyEquiv α β).symm.permCongr
      (Equiv.prodCongrRight fun a => (D a).σ)) : ℤ) : ℂ) = _
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight, Units.coe_prod,
      Int.cast_prod]
  have hp : ∏ x, ((family D).d x : ℂ) = ∏ a, ∏ y, ((D a).d y : ℂ) :=
    (Equiv.prod_comp (familyEquiv α β) (fun p => ((D p.1).d p.2 : ℂ))).trans
      (Fintype.prod_prod_type _)
  rw [jDet, hs, hp, ← Finset.prod_mul_distrib]
  rfl

end Family

end EvenDatum

/-- Monomial block data of `SO_{2n}^η`, the quasi-split even special orthogonal group of
discriminant sign `(-1)^η`: `GL_1(ℝ)` blocks `sgn^{ε} |·|^{iν}`, `GL_2(ℝ)` blocks of weight
`k + 1` twisted by `|det|^{iν}`, and even weights `k_i` of a residual even orthogonal group of
rank `r`, whose parity is forced by the discriminant: `(-1)^r = (-1)^η`. -/
structure EvenData (η : Bool) where
  lines : ℕ
  planes : ℕ
  residualRank : ℕ
  line : Fin lines → Bool × ℝ
  plane : Fin planes → ℕ × ℝ
  weight : Fin residualRank → ℤ
  even : ∀ i, Even (weight i)
  parity : (-1 : ℂ) ^ residualRank = if η then -1 else 1

namespace EvenData

variable {η : Bool} (D : EvenData η)

/-- The rank `n` of the group. -/
def rank : ℕ := D.residualRank + D.lines + 2 * D.planes

/-- The index set of the coordinates of `datum`: residual blocks, then `GL_1` and `GL_2`
blocks. -/
abbrev Coord : Type :=
  ((Fin D.residualRank × Unit) ⊕ (Fin D.lines × Fin 1)) ⊕ (Fin D.planes × Fin 2)

theorem card_coord : Fintype.card D.Coord = D.rank := by
  simp only [Coord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    rank]
  ring

/-- The monomial datum: the residual blocks `Ind (z/|z|)^{k_i}`, then the `GL_1` and the `GL_2`
blocks together with their duals. -/
def datum : EvenDatum D.Coord :=
  EvenDatum.append
    (EvenDatum.append (EvenDatum.family fun i => EvenDatum.cross (D.weight i) (D.even i))
      (EvenDatum.family fun i => EvenDatum.ofGL (GLDatum.line (D.line i).1 (D.line i).2)))
    (EvenDatum.family fun i => EvenDatum.ofGL (GLDatum.plane (D.plane i).1 (D.plane i).2))

theorem jDet_datum : D.datum.jDet = (-1) ^ D.residualRank := by
  rw [datum, EvenDatum.jDet_append, EvenDatum.jDet_append, EvenDatum.jDet_family,
    EvenDatum.jDet_family, EvenDatum.jDet_family]
  simp [EvenDatum.jDet_cross, EvenDatum.jDet_ofGL]

theorem jDet_reindex_datum {m : ℕ} (e : Half m ≃ D.Coord) :
    (D.datum.reindex e).jDet =
      ((realDiscriminant (evenSign η) (evenRoot η) (evenRoot_sq η) RealWeil.j : ℤ) : ℂ) := by
  rw [EvenDatum.jDet_reindex, jDet_datum, realDiscriminant_j, D.parity]
  cases η <;> norm_num [evenSign]

/-- The bounded parameter of block data of positive rank `m + 1`, in coordinates indexed by
some bijection of `Half m` with `Coord`. -/
def parameter {m : ℕ} (h : D.rank = m + 1) : StandardParameter (evenStandard m η) :=
  (D.datum.reindex (Fintype.equivOfCardEq (by
    rw [card_coord, h, Fintype.card_option, Fintype.card_fin]))).toParameter
    (D.jDet_reindex_datum _)

end EvenData

end Langlands.Endoscopy.Real.TemperedParameter
