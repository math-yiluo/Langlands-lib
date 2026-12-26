import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedParameter
import Langlands.LocalFactor.ArchimedeanPairFactor
import Langlands.LocalFactor.ArchimedeanGamma

/-! # Compatibilities of the parameters of the complex classical groups

Weyl conjugation of the characters, products of characters (twists), and the outer reflection of
split `SO_{2m+2}(ℂ)`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean Langlands.RealReductive
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

universe v w w₁ w₂

/-! ### Weyl conjugation -/

section Weyl

variable {n : ℕ}

theorem IsUnitary.of_weylRelated {χ χ' : TorusCharacter n} (hχ : IsUnitary χ)
    (h : WeylRelated χ χ') : IsUnitary χ' := by
  obtain ⟨σ, ε, h⟩ := h
  intro i z
  rw [h i z]
  split_ifs
  · rw [Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  · exact hχ _ _

theorem EvenWeylRelated.weylRelated {χ χ' : TorusCharacter n} (h : EvenWeylRelated χ χ') :
    WeylRelated χ χ' := by
  obtain ⟨σ, ε, -, h⟩ := h
  exact ⟨σ, ε, h⟩

/-- **Weyl lifts**: under Weyl invariance, the diagonal parameter of a Weyl conjugate `χ'` of a
unitary `χ` is a parameter of `I(χ)`. -/
theorem isBCParameter_of_weylRelated (b : Family) (hW : BCPrincipalSeriesWeylStatement b n)
    {d d' : Fin n → ComplexCharacterData} (hd : IsUnitary (dataCharacter d))
    (h : WeylRelated (dataCharacter d) (dataCharacter d')) :
    IsBCParameter b (bcPrincipalSeries b d) (dualParameter b (dataCharacter d')) :=
  ⟨d', hd.of_weylRelated h, hW d d' hd h, ConjugateIn.refl _⟩

theorem isEvenParameter_of_evenWeylRelated {m : ℕ} (hW : EvenPrincipalSeriesWeylStatement m)
    {d d' : Fin (m + 1) → ComplexCharacterData} (hd : IsUnitary (dataCharacter d))
    (h : EvenWeylRelated (dataCharacter d) (dataCharacter d')) :
    IsEvenParameter m (evenPrincipalSeries m d) (evenParameter m (dataCharacter d')) :=
  ⟨d', hd.of_weylRelated h.weylRelated, hW d d' hd h, ConjugateIn.refl _⟩

end Weyl

/-! ### Products and inverses of characters -/

section Twist

variable {n : ℕ}

theorem dataCharacter_mulData (d e : Fin n → ComplexCharacterData) :
    dataCharacter (fun i => ComplexCharacterData.mul (d i) (e i)) = dataCharacter d * dataCharacter e := rfl

theorem IsUnitary.mul {χ χ' : TorusCharacter n} (hχ : IsUnitary χ) (hχ' : IsUnitary χ') :
    IsUnitary (χ * χ') := by
  intro i z
  rw [Pi.mul_apply, ContinuousMonoidHom.mul_apply, Units.val_mul, norm_mul, hχ, hχ', one_mul]

theorem torusValue_mul (χ χ' : TorusCharacter n) (z : ComplexWeil) :
    torusValue (χ * χ') z = torusValue χ z * torusValue χ' z := rfl

/-- The torus parameter of a product of characters is the product of the torus parameters. -/
theorem bcParameter_mul (b : Family) (χ χ' : TorusCharacter n) (z : ComplexWeil) :
    bcParameter b (χ * χ') z = bcParameter b χ z * bcParameter b χ' z := by
  apply Subtype.ext
  change diagonal b (torusValue (χ * χ') z) =
    diagonal b (torusValue χ z) * diagonal b (torusValue χ' z)
  rw [torusValue_mul, map_mul]

theorem evenParameter_mul (m : ℕ) (χ χ' : TorusCharacter (m + 1)) (z : ComplexWeil) :
    evenParameter m (χ * χ') z = evenParameter m χ z * evenParameter m χ' z := by
  apply Subtype.ext
  change diagonal .sp (torusValue (χ * χ') z) =
    diagonal .sp (torusValue χ z) * diagonal .sp (torusValue χ' z)
  rw [torusValue_mul, map_mul]

/-- **Twists**: the parameter of `I(χη)` for unitary `χ`, `η` is the product of the diagonal
parameters of `χ` and of `η`. -/
theorem isBCParameter_mulData (b : Family) {d e : Fin n → ComplexCharacterData}
    (hd : IsUnitary (dataCharacter d)) (he : IsUnitary (dataCharacter e)) :
    IsBCParameter b (bcPrincipalSeries b fun i => ComplexCharacterData.mul (d i) (e i))
      (dualParameter b (dataCharacter d * dataCharacter e)) :=
  isBCParameter_bcPrincipalSeries _ (hd.mul he)

theorem isEvenParameter_mulData (m : ℕ) {d e : Fin (m + 1) → ComplexCharacterData}
    (hd : IsUnitary (dataCharacter d)) (he : IsUnitary (dataCharacter e)) :
    IsEvenParameter m (evenPrincipalSeries m fun i => ComplexCharacterData.mul (d i) (e i))
      (evenParameter m (dataCharacter d * dataCharacter e)) :=
  isEvenParameter_evenPrincipalSeries _ (hd.mul he)

end Twist

/-! ### The outer reflection of `SO_{2m+2}(ℂ)` -/

section Reflection

/-- Precomposition of a Hilbert representation with a continuous endomorphism of the group. -/
def pullback {G : Type v} [Group G] [TopologicalSpace G] (π : HilbertRepresentation.{v, w} G)
    (f : G →* G) (hf : Continuous f) : HilbertRepresentation.{v, w} G where
  Space := π.Space
  action := π.action.comp f
  continuous_action := by
    change Continuous fun p : G × π.Space => π.action (f p.1) p.2
    exact π.continuous_action.comp ((hf.comp continuous_fst).prodMk continuous_snd)

theorem pullback_action {G : Type v} [Group G] [TopologicalSpace G]
    (π : HilbertRepresentation.{v, w} G) (f : G →* G) (hf : Continuous f) (g : G) :
    (pullback π f hf).action g = π.action (f g) := rfl

theorem IsUnitaryEquivalent.pullback {G : Type v} [Group G] [TopologicalSpace G]
    {π : HilbertRepresentation.{v, w₁} G} {π' : HilbertRepresentation.{v, w₂} G}
    (h : IsUnitaryEquivalent π π') (f : G →* G) (hf : Continuous f) :
    IsUnitaryEquivalent (ComplexClassical.pullback π f hf) (ComplexClassical.pullback π' f hf) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun g x => he (f g) x⟩

variable (m : ℕ)

/-- The sign pattern inverting the last coordinate. -/
def lastSign : Fin (m + 1) → Bool := fun i => decide (i = Fin.last m)

theorem card_lastSign : (Finset.univ.filter fun i => lastSign m i = true).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨Fin.last m, by ext i; simp [lastSign]⟩

/-- **The outer reflection**: the permutation matrix exchanging the two middle coordinates. It
lies in `O_{2m+2}(ℂ)` and has determinant `-1`. -/
def outerReflection : GeneralLinear (size .sp (m + 1)) ℂ :=
  monomial (signedPerm .sp 1 (lastSign m)) (1 : Index .sp (m + 1) → ℂˣ)

theorem outerReflection_form :
    ((outerReflection m : GeneralLinear (size .sp (m + 1)) ℂ) : Mat .sp (m + 1) ℂ)ᵀ *
      evenForm m * (outerReflection m : Mat .sp (m + 1) ℂ) = evenForm m :=
  monomial_transpose_mul_mul _ _ (fun _ => (1 : ℂ)) (signedPerm_rev .sp 1 (lastSign m))
    fun _ => by simp

theorem outerReflection_mem : outerReflection m ∈ evenO m true ℂ :=
  mem_evenO_of m _ (outerReflection_form m)

theorem det_outerReflection :
    ((outerReflection m : GeneralLinear (size .sp (m + 1)) ℂ) : Mat .sp (m + 1) ℂ).det = -1 := by
  rw [outerReflection, det_monomial, sign_signedPerm_sp, card_lastSign]
  simp

theorem outerReflection_not_mem : outerReflection m ∉ evenSO m true ℂ := by
  intro h
  have h₂ := (Subgroup.mem_inf.mp h).2
  rw [MonoidHom.mem_ker, Units.ext_iff] at h₂
  change ((outerReflection m : GeneralLinear (size .sp (m + 1)) ℂ) :
    Mat .sp (m + 1) ℂ).det = 1 at h₂
  rw [det_outerReflection] at h₂
  norm_num at h₂

/-- `SO_{2m+2}(ℂ)` is normalized by `O_{2m+2}(ℂ)`. -/
theorem conj_mem_evenSO {θ g : GeneralLinear (size .sp (m + 1)) ℂ} (hθ : θ ∈ evenO m true ℂ)
    (hg : g ∈ evenSO m true ℂ) : θ * g * θ⁻¹ ∈ evenSO m true ℂ := by
  obtain ⟨hgO, hgK⟩ := Subgroup.mem_inf.mp hg
  refine Subgroup.mem_inf.mpr ⟨(evenO m true ℂ).mul_mem ((evenO m true ℂ).mul_mem hθ hgO)
    ((evenO m true ℂ).inv_mem hθ), ?_⟩
  rw [MonoidHom.mem_ker] at hgK ⊢
  rw [map_mul, map_mul, map_inv, hgK, mul_one, mul_inv_cancel]

theorem outerReflection_semiconj (t : Fin (m + 1) → ℂˣ) :
    outerReflection m * diagonal .sp (signedTorus 1 (lastSign m) t) =
      diagonal .sp t * outerReflection m := by
  apply Units.ext
  change (monomial (signedPerm .sp 1 (lastSign m)) (1 : Index .sp (m + 1) → ℂˣ) :
      Mat .sp (m + 1) ℂ) *
      Matrix.diagonal (fun x => (weight .sp x (signedTorus 1 (lastSign m) t) : ℂ)) =
    Matrix.diagonal (fun x => (weight .sp x t : ℂ)) *
      (monomial (signedPerm .sp 1 (lastSign m)) (1 : Index .sp (m + 1) → ℂˣ) :
        Mat .sp (m + 1) ℂ)
  rw [monomial_mul_diagonal]
  congr 2
  funext x
  rw [weight_signedTorus, Equiv.apply_symm_apply]

theorem signedTorus_lastSign_involutive (t : Fin (m + 1) → ℂˣ) :
    signedTorus 1 (lastSign m) (signedTorus 1 (lastSign m) t) = t := by
  funext i
  change (if lastSign m i = true then (if lastSign m i = true then (t i)⁻¹ else t i)⁻¹
    else (if lastSign m i = true then (t i)⁻¹ else t i)) = t i
  split_ifs <;> simp

/-- Conjugation by the outer reflection inverts the last coordinate of the diagonal torus. -/
theorem outerReflection_conj_diagonal (t : Fin (m + 1) → ℂˣ) :
    outerReflection m * diagonal .sp t * (outerReflection m)⁻¹ =
      diagonal .sp (signedTorus 1 (lastSign m) t) := by
  have h := outerReflection_semiconj m (signedTorus 1 (lastSign m) t)
  rw [signedTorus_lastSign_involutive] at h
  rw [h, mul_inv_cancel_right]

/-- Conjugation by the outer reflection, an automorphism of `SO_{2m+2}(ℂ)`. -/
def evenReflect : evenSO m true ℂ →* evenSO m true ℂ where
  toFun g := ⟨outerReflection m * g * (outerReflection m)⁻¹,
    conj_mem_evenSO m (outerReflection_mem m) g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by
    show outerReflection m * ((g : GeneralLinear (size .sp (m + 1)) ℂ) * h) *
        (outerReflection m)⁻¹ =
      (outerReflection m * g * (outerReflection m)⁻¹) * (outerReflection m * h * (outerReflection m)⁻¹)
    group)

theorem coe_evenReflect (g : evenSO m true ℂ) :
    (evenReflect m g : GeneralLinear (size .sp (m + 1)) ℂ) =
      outerReflection m * g * (outerReflection m)⁻¹ := rfl

theorem continuous_evenReflect : Continuous (evenReflect m) := by
  have h : Continuous fun g : evenSO m true ℂ =>
      outerReflection m * (g : GeneralLinear (size .sp (m + 1)) ℂ) * (outerReflection m)⁻¹ :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  exact continuous_induced_rng.mpr h

/-- The character data with the last character inverted. -/
def reflectData (d : Fin (m + 1) → ComplexCharacterData) : Fin (m + 1) → ComplexCharacterData :=
  fun i => if lastSign m i then ComplexCharacterData.inverse (d i) else d i

theorem dataCharacter_reflectData (d : Fin (m + 1) → ComplexCharacterData) (i : Fin (m + 1))
    (z : ComplexWeil) :
    dataCharacter (reflectData m d) i z =
      if lastSign m i then (dataCharacter d ((1 : Equiv.Perm (Fin (m + 1))) i) z)⁻¹
      else dataCharacter d ((1 : Equiv.Perm (Fin (m + 1))) i) z := by
  rw [Equiv.Perm.one_apply]
  show (if lastSign m i = true then ComplexCharacterData.inverse (d i) else d i).character z = _
  split_ifs <;> rfl

theorem weylRelated_reflectData (d : Fin (m + 1) → ComplexCharacterData) :
    WeylRelated (dataCharacter d) (dataCharacter (reflectData m d)) :=
  ⟨1, lastSign m, dataCharacter_reflectData m d⟩

/-- The torus parameter of the reflected characters is the conjugate of the torus parameter by
the outer reflection. -/
theorem evenParameter_reflectData (d : Fin (m + 1) → ComplexCharacterData) (z : ComplexWeil) :
    (evenParameter m (dataCharacter (reflectData m d)) z : GeneralLinear (size .sp (m + 1)) ℂ) =
      outerReflection m * evenParameter m (dataCharacter d) z * (outerReflection m)⁻¹ := by
  rw [coe_evenParameter, coe_evenParameter, torusValue_signed (dataCharacter_reflectData m d),
    outerReflection_conj_diagonal]

/-- **Outer reflection**: composing `I(χ)` with conjugation by the outer reflection gives the
principal series of the characters with the last one inverted. -/
def EvenReflectionStatement : Prop :=
  ∀ d : Fin (m + 1) → ComplexCharacterData, IsUnitary (dataCharacter d) →
    IsUnitaryEquivalent (pullback (evenPrincipalSeries m d) (evenReflect m) (continuous_evenReflect m))
      (evenPrincipalSeries m (reflectData m d))

/-- The conjugate of a parameter by the outer reflection. -/
def reflectParameter (φ : ComplexWeil →* evenSO m true ℂ) : ComplexWeil →* evenSO m true ℂ :=
  (evenReflect m).comp φ

/-- A parameter and its reflection are conjugate under `O_{2m+2}(ℂ)`. -/
theorem conjugateIn_reflectParameter (φ : ComplexWeil →* evenSO m true ℂ) :
    ConjugateIn (evenO m true ℂ) φ (reflectParameter m φ) :=
  ⟨outerReflection m, outerReflection_mem m, fun _ => rfl⟩

variable {m}

/-- **Compatibility with the outer reflection**: under the reflection statement, the reflected
parameter is a parameter of the representation composed with the outer reflection. -/
theorem IsEvenParameter.reflect (hR : EvenReflectionStatement m)
    {π : HilbertRepresentation.{0, w} (evenSO m true ℂ)} {φ : ComplexWeil →* evenSO m true ℂ}
    (h : IsEvenParameter m π φ) :
    IsEvenParameter m (pullback π (evenReflect m) (continuous_evenReflect m))
      (reflectParameter m φ) := by
  obtain ⟨d, hd, he, g, hg, hc⟩ := h
  refine ⟨reflectData m d, hd.of_weylRelated (weylRelated_reflectData m d),
    (he.pullback _ _).trans (hR d hd), ?_⟩
  refine ⟨outerReflection m * g * (outerReflection m)⁻¹,
    conj_mem_evenSO m (outerReflection_mem m) hg, fun z => ?_⟩
  change outerReflection m * (φ z : GeneralLinear (size .sp (m + 1)) ℂ) * (outerReflection m)⁻¹ = _
  rw [hc z, evenParameter_reflectData]
  group

end Reflection

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
