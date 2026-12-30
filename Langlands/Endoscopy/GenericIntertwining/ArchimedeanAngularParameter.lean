import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitCharacter

/-! # Angular parts of archimedean matrix parameters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Weil.Archimedean ClassicalTits ClassicalWeight
open scoped Classical

namespace ArchimedeanClassical

private theorem norm_cast_ne (z : ComplexWeil) : (‖(z : ℂ)‖ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)

/-- Projection to the compact subgroup of the complex Weil group. -/
def complexAngular : ComplexWeil →ₜ* ComplexWeil where
  toFun z := Units.mk0 ((z : ℂ) / ‖(z : ℂ)‖) (div_ne_zero z.ne_zero (norm_cast_ne z))
  map_one' := by apply Units.ext; simp
  map_mul' z w := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, norm_mul, Complex.ofReal_mul, div_mul_div_comm]
  continuous_toFun := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact Units.continuous_val.div
      (Complex.continuous_ofReal.comp Units.continuous_val.norm) norm_cast_ne

theorem complexAngular_unit {z : ComplexWeil} (hz : ‖(z : ℂ)‖ = 1) :
    complexAngular z = z := by
  apply Units.ext
  change (z : ℂ) / ‖(z : ℂ)‖ = _
  rw [hz, Complex.ofReal_one, div_one]

theorem complexAngular_positive {z : ComplexWeil} (hz : (z : ℂ) = (‖(z : ℂ)‖ : ℂ)) :
    complexAngular z = 1 := by
  apply Units.ext
  change (z : ℂ) / ‖(z : ℂ)‖ = 1
  rw [← hz, div_self z.ne_zero]

theorem complexAngular_star (z : ComplexWeil) :
    complexAngular (star z) = star (complexAngular z) := by
  apply Units.ext
  change star (z : ℂ) / ‖star (z : ℂ)‖ = star ((z : ℂ) / ‖(z : ℂ)‖)
  rw [norm_star, star_div₀, Complex.star_def, Complex.conj_ofReal]

/-- Keep the coset of `j` and project its complex coordinate to the circle. -/
def realAngular : RealWeil →ₜ* RealWeil where
  toFun w := (complexAngular w.complexPart, w.parity)
  map_one' := by
    change ((complexAngular 1, false) : RealWeil) = (1, false)
    rw [map_one]
  map_mul' := by
    rintro ⟨z, a⟩ ⟨w, b⟩
    refine RealWeil.ext ?_ rfl
    change complexAngular (z * (if a then star w else w) * (if a && b then -1 else 1)) =
      complexAngular z * (if a then star (complexAngular w) else complexAngular w) *
        (if a && b then -1 else 1)
    have hn : complexAngular (-1) = -1 := complexAngular_unit (by simp)
    rw [map_mul, map_mul]
    cases a <;> cases b <;> simp [complexAngular_star, hn]
  continuous_toFun := (complexAngular.continuous.comp RealWeil.continuous_complexPart).prodMk
    RealWeil.continuous_parity

theorem realAngular_j : realAngular RealWeil.j = RealWeil.j := by
  change ((complexAngular 1, true) : RealWeil) = (1, true)
  rw [map_one]

theorem realAngular_ofComplex (z : ComplexWeil) :
    realAngular (RealWeil.ofComplex z) = RealWeil.ofComplex (complexAngular z) := rfl

/-- The positive scalar with the same ordinary absolute value. -/
def radius (z : ComplexWeil) : ComplexWeil := Units.mk0 _ (norm_cast_ne z)

theorem radius_mul_angular (z : ComplexWeil) : radius z * complexAngular z = z := by
  apply Units.ext
  change (‖(z : ℂ)‖ : ℂ) * ((z : ℂ) / ‖(z : ℂ)‖) = (z : ℂ)
  rw [mul_div_cancel₀ _ (norm_cast_ne z)]

theorem radius_mul_realAngular (w : RealWeil) :
    RealWeil.ofComplex (radius w.complexPart) * realAngular w = w := by
  obtain ⟨z, b⟩ := w
  refine RealWeil.ext ?_ (by cases b <;> rfl)
  change radius z * complexAngular z * 1 = z
  rw [mul_one, radius_mul_angular]

end ArchimedeanClassical

namespace ClassicalAdjoint.Parameter

open ArchimedeanClassical

variable {k : Kind} {n : ℕ} {L : Levi k n} {t : Twist}
  {W : Type} [Group W] [TopologicalSpace W] {η : W →ₜ* ℂˣ}

/-- Precomposition by an endomorphism preserving the diagram character. -/
def reindexWeil (φ : Parameter L t η) (f : W →ₜ* W) (hf : ∀ w, η (f w) = η w) :
    Parameter L t η where
  toFun w := φ.toFun (f w)
  continuous := φ.continuous.comp f.continuous
  dual w := φ.dual (f w)
  levi w := φ.levi (f w)
  cocycle g h := by rw [map_mul, φ.cocycle, hf]

theorem Bounded.reindexWeil {φ : Parameter L t η} (hφ : φ.Bounded)
    (f : W →ₜ* W) (hf : ∀ w, η (f w) = η w) : (φ.reindexWeil f hf).Bounded := by
  refine IsCompact.of_isClosed_subset hφ isClosed_closure (closure_mono ?_)
  rintro _ ⟨w, rfl⟩
  exact ⟨f w, rfl⟩

theorem rootValue_one (φ : Parameter L .split η) (x : Lattice n) :
    φ.rootValue x 1 = 1 := by
  simp [rootValue, blockMatrix_one]

theorem rootValue_mul (φ : Parameter L .split η) (ht : Twist.split.Fits L)
    (h : L.splitCenter = ⊤) (x : Lattice n) (g w : W) :
    φ.rootValue x (g * w) = φ.rootValue x g * φ.rootValue x w := by
  unfold rootValue
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [blockMatrix_mul ht (by decide) φ (coord_full h i), Matrix.det_mul, mul_zpow]

section Complex

variable (φ : Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))

def angularComplex : Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ) :=
  φ.reindexWeil complexAngular (fun _ => rfl)

theorem angularComplex_bounded (hφ : φ.Bounded) : φ.angularComplex.Bounded :=
  hφ.reindexWeil complexAngular (fun _ => rfl)

theorem angularComplex_block (i : Fin n) {z : ComplexWeil} (hz : ‖(z : ℂ)‖ = 1) :
    φ.angularComplex.blockMatrix i z = φ.blockMatrix i z := by
  change φ.blockMatrix i (complexAngular z) = _
  rw [complexAngular_unit hz]

theorem angularComplex_radial (x : Lattice n) {z : ComplexWeil}
    (hz : (z : ℂ) = (‖(z : ℂ)‖ : ℂ)) : φ.angularComplex.rootValue x z = 1 := by
  change φ.rootValue x (complexAngular z) = _
  rw [complexAngular_positive hz, rootValue_one]

theorem complex_factorization (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤)
    (x : Lattice n) (z : ComplexWeil) :
    φ.rootValue x z = φ.rootValue x (radius z) * φ.angularComplex.rootValue x z := by
  have he := φ.rootValue_mul ht h x (radius z) (complexAngular z)
  rw [radius_mul_angular] at he
  exact he

end Complex

section Real

variable (φ : Parameter L .split component)

def angularReal : Parameter L .split component :=
  φ.reindexWeil realAngular (fun _ => rfl)

theorem angularReal_bounded (hφ : φ.Bounded) : φ.angularReal.Bounded :=
  hφ.reindexWeil realAngular (fun _ => rfl)

theorem angularReal_sign : φ.angularReal.realBlockSign = φ.realBlockSign := by
  funext i
  change (φ.blockMatrix i (realAngular RealWeil.j)).det = (φ.blockMatrix i RealWeil.j).det
  rw [realAngular_j]

theorem angularReal_radial (x : Lattice n) {z : ComplexWeil}
    (hz : (z : ℂ) = (‖(z : ℂ)‖ : ℂ)) :
    φ.angularReal.rootValue x (RealWeil.ofComplex z) = 1 := by
  change φ.rootValue x (realAngular (RealWeil.ofComplex z)) = _
  rw [realAngular_ofComplex, complexAngular_positive hz, map_one, rootValue_one]

theorem real_factorization (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤)
    (x : Lattice n) (w : RealWeil) :
    φ.rootValue x w = φ.rootValue x (RealWeil.ofComplex (radius w.complexPart)) *
      φ.angularReal.rootValue x w := by
  have he := φ.rootValue_mul ht h x (RealWeil.ofComplex (radius w.complexPart)) (realAngular w)
  rw [radius_mul_realAngular] at he
  exact he

end Real
end ClassicalAdjoint.Parameter
end Langlands.Endoscopy.GenericIntertwining
