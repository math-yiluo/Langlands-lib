import Langlands.Endoscopy.Real.RealDiscreteDiscriminantStatement
import Langlands.LocalFactor.ArchimedeanAttachment
import Langlands.HarmonicAnalysis.ArchimedeanCharacterParameters

/-! # Orthogonal real Weil planes and even angular weights -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Parameter Weil.Archimedean RealWeil Module

/-- The angular character with weight twice the index. -/
def planeCharacter (k : ℕ) : ComplexWeil →ₜ* ℂˣ where
  toFun z := (z / star z) ^ k
  map_one' := by simp
  map_mul' z w := by rw [star_mul, mul_comm (star w), mul_div_mul_comm, mul_pow]
  continuous_toFun := by fun_prop

@[simp] theorem planeCharacter_neg_one (k : ℕ) : planeCharacter k (-1) = 1 := by
  change ((-1 : ℂˣ) / star (-1)) ^ k = 1
  rw [show star (-1 : ℂˣ) = -1 from Units.ext (by simp), div_self', one_pow]

@[simp] theorem planeCharacter_star (k : ℕ) (z : ComplexWeil) :
    planeCharacter k (star z) = (planeCharacter k z)⁻¹ := by
  change (star z / star (star z)) ^ k = ((z / star z) ^ k)⁻¹
  rw [star_star, ← inv_pow, inv_div]

/-- The same character in the polar convention for complex local factors. -/
def planeData (k : ℕ) : LocalFactor.Archimedean.ComplexCharacterData where
  character := planeCharacter k
  weight := (↑(2 * k) : ℤ)
  exponent := 0
  character_eq z := by
    rw [mul_zero, Complex.cpow_zero, mul_one, zpow_natCast, pow_mul]
    change ((z / star z : ℂˣ) ^ k).val = _
    rw [Units.val_pow_eq_pow_val]
    apply congrArg (· ^ k)
    rw [Units.val_div_eq_div_val, Units.coe_star]
    change (z : ℂ) / (starRingEnd ℂ) (z : ℂ) = _
    rw [div_pow, ← Complex.mul_conj', sq, mul_div_mul_left _ _ z.ne_zero]

variable {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

/-- Continuity of the standard representation in the original orthogonal coordinates. -/
theorem OrthogonalSection.continuous_apply
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL) (x : Space m ℂ) :
    Continuous (fun w => (φ.toFull w).val x) := by
  let b := orthogonalBasis m
  let e := (Matrix.GeneralLinearGroup.toLin' b).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (Space m ℂ))
  have h (w) : e (φ.toGL w) = (φ.toFull w).val := e.apply_symm_apply _
  have hc : Continuous (fun w => (φ.toGL w).val) := Units.continuous_val.comp hφ.2.1
  have hl := (Fintype.linearCombination ℂ b).continuous_of_finiteDimensional
  refine (hl.comp (hc.matrix_mulVec (continuous_const (y := ⇑(b.repr x))))).congr ?_
  intro w
  change Fintype.linearCombination ℂ b (Matrix.mulVec (φ.toGL w).val ⇑(b.repr x)) = _
  rw [← Matrix.GeneralLinearGroup.toLin'_apply]
  exact DFunLike.congr_fun (h w) x

/-- The block equivalence is purely algebraic, but all its orbit maps are continuous. -/
theorem OrthogonalBlocks.continuous_apply {ι : Type*} [Fintype ι]
    (D : OrthogonalBlocks φ.toFull ι)
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL) (i : ι) (x : Fin (D.dim i) → ℂ) :
    Continuous (fun w => columnRep (D.block i) w x) := by
  classical
  let y : ∀ i, Fin (D.dim i) → ℂ := Pi.single i x
  have hc := OrthogonalSection.continuous_apply hφ (D.coord.symm y)
  have hl := D.coord.toLinearMap.continuous_of_finiteDimensional
  refine ((_root_.continuous_apply i).comp (hl.comp hc)).congr ?_
  intro w
  change D.coord ((φ.toFull w).val (D.coord.symm y)) i = _
  rw [D.equivariant, D.coord.apply_symm_apply, show y i = x by simp [y]]

variable {n : ℕ} {r : RealWeil →* Matrix.GeneralLinearGroup (Fin n) ℂ}

/-- A continuously varying eigenvalue on a fixed nonzero vector is an actual
continuous character of the complex Weil subgroup. -/
theorem exists_eigencharacter {v : Fin n → ℂ} (hv : v ≠ 0)
    (hc : Continuous (fun w => columnRep r w v))
    (he : ∀ z, ∃ c : ℂ, columnRep r (ofComplex z) v = c • v) :
    ∃ η : ComplexWeil →ₜ* ℂˣ, ∀ z, columnRep r (ofComplex z) v = (η z : ℂ) • v := by
  choose c h using he
  let e : ComplexWeil →* ℂ :=
    { toFun := c
      map_one' := by
        apply smul_left_injective ℂ hv
        dsimp only
        rw [← h, map_one, map_one, one_smul, Module.End.one_apply]
      map_mul' := by
        intro x y
        apply smul_left_injective ℂ hv
        dsimp only
        rw [← h, map_mul, map_mul, Module.End.mul_apply, h, map_smul, h, smul_smul, mul_comm] }
  have hcont : Continuous e := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    refine (((continuous_apply i).comp (hc.comp ofComplex.continuous)).div_const (v i)).congr ?_
    intro z
    change columnRep r (ofComplex z) v i / v i = c z
    rw [h, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]
  exact ⟨⟨e.toHomUnits, Units.isEmbedding_val₀.continuous_iff.mpr hcont⟩, h⟩

/-- The two characters of the complex subgroup on an orthogonal plane are
inverse to one another and trivial on the square of the lift. -/
theorem plane_eigencharacters (hirr : (columnRep r).IsIrreducible)
    (hp : HasParity (.untwisted RealWeil) r 1) (hn : n = 2)
    (hc : ∀ v, Continuous (fun w => columnRep r w v)) :
    ∃ (b : Basis (Fin 2) ℂ (Fin n → ℂ)) (η : ComplexWeil →ₜ* ℂˣ),
      η (-1) = 1 ∧ (∀ z, η (star z) = (η z)⁻¹) ∧
      (∀ z, columnRep r (ofComplex z) (b 0) = (η z : ℂ) • b 0) ∧
      (∀ z, columnRep r (ofComplex z) (b 1) = (η (star z) : ℂ) • b 1) ∧
      columnRep r j (b 0) = b 1 ∧ columnRep r j (b 1) = b 0 := by
  obtain ⟨b, he, hj, hj'⟩ := exists_j_swap_basis hirr hp hn
  obtain ⟨η, hη⟩ := exists_eigencharacter (b.ne_zero 0) (hc _) he
  have he' (z : ComplexWeil) : columnRep r (ofComplex z) (b 1) = (η (star z) : ℂ) • b 1 := by
    have h : ofComplex z * j = j * ofComplex (star z) := by rw [j_mul_ofComplex, star_star]
    rw [← hj, ← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply, hη, map_smul]
  refine ⟨b, η, ?_, ?_, hη, he', hj, hj'⟩
  · apply Units.ext
    apply smul_left_injective ℂ (b.ne_zero 0)
    dsimp only
    rw [← hη, ← j_sq, map_mul, Module.End.mul_apply, hj, hj', Units.val_one, one_smul]
  · obtain ⟨B, ⟨hB, hi⟩, _⟩ := hp.2
    by_cases h : B (b 0) (b 0) = 0
    · have hpair : B (b 0) (b 1) ≠ 0 := by
        intro hz
        apply b.ne_zero 0
        apply hB.1
        intro y
        rw [← b.sum_repr y, map_sum, Fin.sum_univ_two]
        simp [map_smul, h, hz]
      intro z
      have hfix : B (columnRep r (ofComplex z) (b 0)) (columnRep r (ofComplex z) (b 1)) =
          B (b 0) (b 1) := hi _ _ _
      rw [hη, he', map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul, ← mul_assoc] at hfix
      apply eq_inv_of_mul_eq_one_left
      apply Units.ext
      rw [Units.val_mul, Units.val_one]
      exact mul_right_cancel₀ hpair (hfix.trans (one_mul _).symm)
    · have htriv (z : ComplexWeil) : η z = 1 := by
        obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) zero_lt_two
        have hy0 : y ≠ 0 := fun h0 => z.ne_zero (hy.symm.trans (by simp [h0]))
        let t := Units.mk0 y hy0
        have ht : z = t * t := Units.ext (by simpa [sq, t] using hy.symm)
        have hfix : B (columnRep r (ofComplex t) (b 0)) (columnRep r (ofComplex t) (b 0)) =
            B (b 0) (b 0) := hi _ _ _
        rw [hη, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul, ← mul_assoc] at hfix
        rw [ht, map_mul]
        exact Units.ext (mul_right_cancel₀ h (hfix.trans (one_mul _).symm))
      intro z
      rw [htriv, htriv, inv_one]

/-- Restriction to the unit circle determines a conjugate-inverse character.
Triviality at `-1` makes its angular weight even. -/
theorem even_angular_weight (η : ComplexWeil →ₜ* ℂˣ) (h₁ : η (-1) = 1)
    (hs : ∀ z, η (star z) = (η z)⁻¹) :
    ∃ k : ℤ, ∀ z : ComplexWeil, η z = (z / star z) ^ k := by
  have hc : Continuous Circle.toUnits :=
    Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
  obtain ⟨n, hn⟩ := HarmonicAnalysis.exists_zpow_of_continuous_circle_mul
    (fun z => (η (Circle.toUnits z) : ℂ)) (Units.continuous_val.comp (η.continuous.comp hc))
    (by rw [map_one, map_one, Units.val_one]) (by intro x y; rw [map_mul, map_mul, Units.val_mul])
    (fun z => (η _).ne_zero)
  have heven : Even n := by
    have h := hn (-1)
    rw [show Circle.toUnits (-1) = -1 from Units.ext rfl, h₁, Units.val_one,
      Circle.coe_neg, Circle.coe_one, neg_one_zpow_eq_ite] at h
    split at h
    · assumption
    · norm_num at h
  obtain ⟨k, hk⟩ := heven
  refine ⟨k, fun z => ?_⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) zero_lt_two
  have hy0 : y ≠ 0 := fun h0 => z.ne_zero (hy.symm.trans (by simp [h0]))
  let t := Units.mk0 y hy0
  have ht : z = t * t := Units.ext (by simpa [sq, t] using hy.symm)
  let u : Circle := ⟨((t / star t : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [Units.val_div_eq_div_val, Units.coe_star, norm_div, norm_star, div_self]
    exact norm_ne_zero_iff.mpr t.ne_zero)⟩
  have hu : η (t / star t) = (t / star t) ^ n := by
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val]
    have hue : Circle.toUnits u = t / star t := Units.ext rfl
    have hnu := hn u
    rw [hue] at hnu
    exact hnu
  have hη : η z = η (t / star t) := by rw [ht, map_mul, map_div, hs, div_inv_eq_mul]
  rw [hη, hu, hk, ← two_mul, zpow_mul, zpow_ofNat, ht, star_mul, sq, mul_div_mul_comm]

/-- A continuous irreducible orthogonal plane is induced from a unique
positive even angular weight. The index is half that weight. -/
def RealPlaneStatement : Prop :=
  ∀ {n : ℕ} (r : RealWeil →* Matrix.GeneralLinearGroup (Fin n) ℂ), n = 2 →
    (columnRep r).IsIrreducible → HasParity (.untwisted RealWeil) r 1 →
    (∀ v, Continuous (fun w => columnRep r w v)) →
    ∃! k : ℕ, 0 < k ∧ Nonempty ((columnRep r).Equiv (twoDimensionalAction (planeCharacter k)))

/-- The positive half-weights of the planes in a real L-parameter with
multiplicity-free orthogonal blocks are pairwise distinct. -/
theorem RealPlaneStatement.weights (h : RealPlaneStatement) {ι : Type*} [Fintype ι]
    (D : OrthogonalBlocks φ.toFull ι)
    (hφ : IsL (k := .archimedean) (W := RealWeil) φ.toGL) :
    ∃ k : {i // D.dim i = 2} ↪ ℕ, ∀ i, 0 < k i ∧
      Nonempty ((columnRep (D.block i.val)).Equiv (planeData (k i)).realInducedRepresentation.val.representation) := by
  let I := {i // D.dim i = 2}
  have hex (i : I) := (h (D.block i.val) i.property (D.irreducible i.val)
    (D.parity i.val) (D.continuous_apply hφ i.val)).exists
  choose k hk using hex
  have hi : Function.Injective k := by
    intro i l he
    apply Subtype.ext
    by_contra hne
    obtain ⟨e⟩ := (hk i).2
    obtain ⟨f⟩ := (hk l).2
    rw [he] at e
    exact (D.distinct _ _ hne).false (e.trans f.symm)
  exact ⟨⟨k, hi⟩, hk⟩

end Langlands.Endoscopy.Real
