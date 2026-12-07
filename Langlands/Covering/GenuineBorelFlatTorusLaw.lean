import Langlands.Covering.GenuineBorelIntertwiningTorusLaw
import Langlands.Covering.GenuineBorelFlatFamilies

/-! # Flat families and the induced law of the Borel intertwining integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField
open Langlands.Global.PrimitiveAdelicHeight
open scoped NNReal

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

section Height

private theorem ofReal_ideleNorm_ne_zero (x : Ideles K) :
    (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (IdeleAbsoluteValue.full K x).ne_zero)

/-- The unramified character `∏ᵢ ‖tᵢ‖^{νᵢ}` never vanishes. -/
theorem borelHeightCharacter_ne_zero (ν : Fin r → ℂ) (t : Fin r → Ideles K) :
    borelHeightCharacter ν t ≠ 0 := by
  rw [borelHeightCharacter_eq_exp_sum]
  exact Complex.exp_ne_zero _

@[simp]
theorem borelHeightCharacter_one (ν : Fin r → ℂ) :
    borelHeightCharacter ν (1 : Fin r → Ideles K) = 1 := by
  simp [borelHeightCharacter]

theorem borelHeightCharacter_mul (ν : Fin r → ℂ) (t t' : Fin r → Ideles K) :
    borelHeightCharacter ν (t * t') = borelHeightCharacter ν t * borelHeightCharacter ν t' := by
  simp only [borelHeightCharacter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, map_mul, Units.val_mul, NNReal.coe_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]

theorem borelHeightCharacter_add (ν μ : Fin r → ℂ) (t : Fin r → Ideles K) :
    borelHeightCharacter (ν + μ) t = borelHeightCharacter ν t * borelHeightCharacter μ t := by
  simp only [borelHeightCharacter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Complex.cpow_add _ _ (ofReal_ideleNorm_ne_zero (t i))]

@[simp]
theorem borelHeightCharacter_zero (t : Fin r → Ideles K) : borelHeightCharacter 0 t = 1 := by
  simp [borelHeightCharacter]

theorem borelHeightCharacter_neg (ν : Fin r → ℂ) (t : Fin r → Ideles K) :
    borelHeightCharacter (-ν) t = (borelHeightCharacter ν t)⁻¹ := by
  simp only [borelHeightCharacter, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, Complex.cpow_neg]

/-- Permuting the ideles permutes the parameter: `∏ᵢ ‖t_{w i}‖^{νᵢ} = ∏ᵢ ‖tᵢ‖^{ν_{w⁻¹ i}}`. -/
theorem borelHeightCharacter_comp_perm (w : Equiv.Perm (Fin r)) (ν : Fin r → ℂ)
    (t : Fin r → Ideles K) :
    borelHeightCharacter ν (t ∘ w) = borelHeightCharacter (fun i => ν (w⁻¹ i)) t := by
  unfold borelHeightCharacter
  exact Fintype.prod_equiv w _ _ (fun i => by simp)

/-- `‖∏ᵢ ‖tᵢ‖^{νᵢ}‖ = ∏ᵢ ‖tᵢ‖^{Re νᵢ}`. -/
theorem norm_borelHeightCharacter (ν : Fin r → ℂ) (t : Fin r → Ideles K) :
    ‖borelHeightCharacter ν t‖ =
      ∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ (ν i).re := by
  rw [borelHeightCharacter, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Complex.norm_cpow_eq_rpow_re_of_pos
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (IdeleAbsoluteValue.full K (t i)).ne_zero)) _

/-- The unramified character `t ↦ ∏ᵢ ‖tᵢ‖^{νᵢ}` of the idele torus `(𝔸_K^×)^r`, as a
homomorphism to `ℂˣ`. -/
def borelHeightCharacterHom (ν : Fin r → ℂ) : (Fin r → Ideles K) →* ℂˣ where
  toFun t := Units.mk0 (borelHeightCharacter ν t) (borelHeightCharacter_ne_zero ν t)
  map_one' := Units.ext (borelHeightCharacter_one ν)
  map_mul' t t' := Units.ext (borelHeightCharacter_mul ν t t')

@[simp]
theorem coe_borelHeightCharacterHom (ν : Fin r → ℂ) (t : Fin r → Ideles K) :
    (borelHeightCharacterHom ν t : ℂ) = borelHeightCharacter ν t :=
  rfl

end Height

section Iwasawa

/-- Left multiplication by an upper triangular matrix with diagonal `d` multiplies an Iwasawa
diagonal by `d`. -/
theorem IsBorelIwasawaDiagonal.upperTriangular_mul {x b : AdelicGL K r} {t d : Fin r → Ideles K}
    (h : IsBorelIwasawaDiagonal x t) (hb : b ∈ upperTriangularSubgroup r (Adeles K))
    (hd : ∀ i, (b : Matrix (Fin r) (Fin r) (Adeles K)) i i = (d i : Adeles K)) :
    IsBorelIwasawaDiagonal (b * x) (d * t) := by
  obtain ⟨β, κ, ⟨hx, hβ, hκ⟩, ht⟩ := h
  refine ⟨b * β, κ, ⟨by rw [hx, mul_assoc], mul_mem hb hβ, hκ⟩, fun i => ?_⟩
  rw [Units.val_mul, diag_mul_of_isUpperTriangular hb hβ, hd, ht, Pi.mul_apply, Units.val_mul]

/-- `diag(d) x` has the Iwasawa diagonal `d t` when `x` has the Iwasawa diagonal `t`. -/
theorem IsBorelIwasawaDiagonal.diagonal_mul {x : AdelicGL K r} {t : Fin r → Ideles K}
    (h : IsBorelIwasawaDiagonal x t) (d : Fin r → Ideles K) :
    IsBorelIwasawaDiagonal (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) d * x)
      (d * t) :=
  h.upperTriangular_mul (borelDiagonal K r d).2 (fun i => by
    simp [GroupScheme.GeneralLinear.diagonalMatrixUnits_val])

/-- Left multiplication by an upper unitriangular matrix keeps the Iwasawa diagonal. -/
theorem IsBorelIwasawaDiagonal.unipotent_mul {x u : AdelicGL K r} {t : Fin r → Ideles K}
    (h : IsBorelIwasawaDiagonal x t) (hu : u ∈ upperUnipotent r (Adeles K)) :
    IsBorelIwasawaDiagonal (u * x) t := by
  simpa using h.upperTriangular_mul (d := 1) hu.1 (fun i => by
    rw [Pi.one_apply, Units.val_one]
    exact hu.2 i)

end Iwasawa

section Twist

variable {E : Type v} [Group E] {p : E →* AdelicGL K r}

theorem diagonalMatrixUnits_injective {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    Function.Injective (GroupScheme.GeneralLinear.diagonalMatrixUnits R : (ι → Rˣ) → _) := by
  intro t t' h
  funext i
  apply Units.ext
  have := congrArg (fun g : GL ι R => (g : Matrix ι ι R) i i) h
  simpa [GroupScheme.GeneralLinear.diagonalMatrixUnits_val] using this

variable {M : Subgroup E}

private def torusCoord (hT : M ≤ borelTorusPreimage p) (m : M) : Fin r → Ideles K :=
  (mem_borelTorusPreimage_iff.mp (hT m.2)).choose

private theorem torusCoord_spec (hT : M ≤ borelTorusPreimage p) (m : M) :
    p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (torusCoord hT m) :=
  (mem_borelTorusPreimage_iff.mp (hT m.2)).choose_spec

private theorem torusCoord_eq (hT : M ≤ borelTorusPreimage p) {m : M} {t : Fin r → Ideles K}
    (ht : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t) :
    torusCoord hT m = t :=
  diagonalMatrixUnits_injective ((torusCoord_spec hT m).symm.trans ht)

/-- The idele coordinates `t` of an element `m` of a subgroup `M` of the torus preimage,
`p(m) = diag(t)`, as a homomorphism `M →* (𝔸_K^×)^r`. -/
def borelTorusCoordinates (hT : M ≤ borelTorusPreimage p) : M →* (Fin r → Ideles K) where
  toFun := torusCoord hT
  map_one' := torusCoord_eq hT (by rw [OneMemClass.coe_one, map_one, map_one])
  map_mul' m m' := torusCoord_eq hT (by
    rw [Subgroup.coe_mul, map_mul, torusCoord_spec hT m, torusCoord_spec hT m', map_mul])

theorem map_eq_diagonalMatrixUnits_borelTorusCoordinates (hT : M ≤ borelTorusPreimage p)
    (m : M) :
    p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (borelTorusCoordinates hT m) :=
  torusCoord_spec hT m

theorem borelTorusCoordinates_eq (hT : M ≤ borelTorusPreimage p) {m : M}
    {t : Fin r → Ideles K}
    (ht : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t) :
    borelTorusCoordinates hT m = t :=
  torusCoord_eq hT ht

/-- The unramified twist `m ↦ ∏ᵢ ‖tᵢ‖^{νᵢ}`, `p(m) = diag(t)`, a character of a subgroup `M` of
the torus preimage. For a character `χ` of `M`, `χ * borelTorusTwist hT ν` is the character
`χ |·|^ν` of the inducing data of the flat family at `ν`. -/
def borelTorusTwist (hT : M ≤ borelTorusPreimage p) (ν : Fin r → ℂ) : M →* ℂˣ :=
  (borelHeightCharacterHom ν).comp (borelTorusCoordinates hT)

theorem borelTorusTwist_apply (hT : M ≤ borelTorusPreimage p) (ν : Fin r → ℂ) {m : M}
    {t : Fin r → Ideles K}
    (ht : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t) :
    (borelTorusTwist hT ν m : ℂ) = borelHeightCharacter ν t := by
  rw [borelTorusTwist, MonoidHom.comp_apply, coe_borelHeightCharacterHom,
    borelTorusCoordinates_eq hT ht]

theorem borelTorusTwist_add (hT : M ≤ borelTorusPreimage p) (ν μ : Fin r → ℂ) :
    borelTorusTwist hT (ν + μ) = borelTorusTwist hT ν * borelTorusTwist hT μ := by
  ext m
  simp only [borelTorusTwist, MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul,
    coe_borelHeightCharacterHom, borelHeightCharacter_add]

@[simp]
theorem borelTorusTwist_zero (hT : M ≤ borelTorusPreimage p) : borelTorusTwist hT 0 = 1 := by
  ext m
  simp [borelTorusTwist]

/-- The absolute value of the twist: `|∏ᵢ ‖tᵢ‖^{νᵢ}| = ∏ᵢ ‖tᵢ‖^{Re νᵢ}`. -/
theorem norm_borelTorusTwist (hT : M ≤ borelTorusPreimage p) (ν : Fin r → ℂ) {m : M}
    {t : Fin r → Ideles K}
    (ht : p m = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t) :
    ‖(borelTorusTwist hT ν m : ℂ)‖ =
      ∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ (ν i).re := by
  rw [borelTorusTwist_apply hT ν ht, norm_borelHeightCharacter]

/-- Conjugation by `x` is compatible with products of characters. -/
theorem IsConjugateCharacter.mul {x : E} {χ χ' ψ ψ' : M →* ℂˣ}
    (hχ : IsConjugateCharacter x χ χ') (hψ : IsConjugateCharacter x ψ ψ') :
    IsConjugateCharacter x (χ * ψ) (χ' * ψ') := by
  obtain ⟨hx, rfl⟩ := hχ
  obtain ⟨-, rfl⟩ := hψ
  exact ⟨hx, rfl⟩

/-- The conjugate of the twist by `ν` under an element `x` of the normalizer of `M` lying over
the permutation matrix `P_w` is the twist by `wν`, `(wν)ᵢ = ν_{w⁻¹ i}`. -/
theorem isConjugateCharacter_borelTorusTwist (hT : M ≤ borelTorusPreimage p) {x : E}
    (hx : x ∈ Subgroup.normalizer (M : Set E)) {w : Equiv.Perm (Fin r)}
    (hpx : p x = GroupScheme.GeneralLinear.permGL (Adeles K) w) (ν : Fin r → ℂ) :
    IsConjugateCharacter x (borelTorusTwist hT ν) (borelTorusTwist hT (fun i => ν (w⁻¹ i))) := by
  refine ⟨hx, ?_⟩
  ext m
  obtain ⟨t, ht⟩ := mem_borelTorusPreimage_iff.mp (hT m.2)
  have hm₀ : ((M.normalizerMonoidHom (⟨x, hx⟩ : Subgroup.normalizer (M : Set E))⁻¹ m : M) : E) =
      x⁻¹ * m * x := by
    simp
  rw [MonoidHom.comp_apply, borelTorusTwist_apply hT _ ht, MulEquiv.coe_toMonoidHom,
    borelTorusTwist_apply hT ν (t := t ∘ w), borelHeightCharacter_comp_perm]
  rw [hm₀, map_mul, map_mul, map_inv, hpx, ht, permGL_inv_mul_diagonalMatrixUnits_mul]

/-- Dividing by the height character: `G g = ∏ᵢ ‖tᵢ‖^{νᵢ} · F(-ν) g` for the flat family `F`
through `G` and the diagonal `t` of an Iwasawa factorization of `p(g)`. -/
theorem eq_borelHeightCharacter_mul_flatBorelFamily_neg (G : E → ℂ) (ν : Fin r → ℂ) {g : E}
    {t : Fin r → Ideles K} (ht : IsBorelIwasawaDiagonal (p g) t) :
    G g = borelHeightCharacter ν t * flatBorelFamily p G (-ν) g := by
  rw [isFlatBorelFamily_flatBorelFamily p G (-ν) g t ht, borelHeightCharacter_neg, ← mul_assoc,
    mul_inv_cancel₀ (borelHeightCharacter_ne_zero ν t), one_mul]

variable [TopologicalSpace E] {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

/-- The lift of the rational permutation matrix `P_w` lies over the adelic `P_w`. -/
theorem UnipotentLiftFamily.map_permGL (U : UnipotentLiftFamily p s) (w : Equiv.Perm (Fin r)) :
    p (s (GroupScheme.GeneralLinear.permGL K w)) =
      GroupScheme.GeneralLinear.permGL (Adeles K) w := by
  rw [U.map_rational, permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation,
    permGL_eq_permutation]

/-- **The induced law of a flat family.** If `f` satisfies the induced law for a subgroup `M`
of the torus preimage and a character `χ`, then every member `F ν` of the flat family through
`f` satisfies it for the twisted character `χ |·|^ν`. -/
theorem isBorelInducedLaw_of_isFlatBorelFamily (hM : M ≤ borelPreimage p)
    (hT : M ≤ borelTorusPreimage p) {χ : M →* ℂˣ} {f : E → ℂ} {F : (Fin r → ℂ) → E → ℂ}
    (hf : IsBorelInducedLaw p U M hM χ f) (hF : IsFlatBorelFamily p f F) (ν : Fin r → ℂ) :
    IsBorelInducedLaw p U M hM (χ * borelTorusTwist hT ν) (F ν) := by
  refine ⟨fun m e => ?_, fun h x e => ?_⟩
  · obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p e)
    have hpm := map_eq_diagonalMatrixUnits_borelTorusCoordinates hT m
    have hme : IsBorelIwasawaDiagonal (p (m * e)) (borelTorusCoordinates hT m * t) := by
      rw [map_mul, hpm]
      exact ht.diagonal_mul _
    rw [hF ν _ _ hme, hF ν e t ht, hf.1 m e, borelHeightCharacter_mul, MonoidHom.mul_apply,
      Units.val_mul, borelTorusTwist_apply hT ν hpm]
    ring
  · obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p e)
    have hue : IsBorelIwasawaDiagonal (p (U.lift h x * e)) t := by
      rw [map_mul]
      refine ht.unipotent_mul ?_
      rw [show p (U.lift h x) = blockUnipotent h (Multiplicative.toAdd x) from
        U.isUnipotentLift h _]
      exact blockUnipotent_mem_upperUnipotent h _
    rw [hF ν _ _ hue, hF ν e t ht, hf.2 h x e]

/-- If `G` satisfies the induced law for `χ |·|^ν`, then `g ↦ G g / ∏ᵢ ‖tᵢ‖^{νᵢ}` satisfies it
for `χ`. -/
theorem isBorelInducedLaw_flatBorelFamily_neg (hM : M ≤ borelPreimage p)
    (hT : M ≤ borelTorusPreimage p) {χ : M →* ℂˣ} {ν : Fin r → ℂ} {G : E → ℂ}
    (hG : IsBorelInducedLaw p U M hM (χ * borelTorusTwist hT ν) G) :
    IsBorelInducedLaw p U M hM χ (flatBorelFamily p G (-ν)) := by
  have h := isBorelInducedLaw_of_isFlatBorelFamily U hM hT hG
    (isFlatBorelFamily_flatBorelFamily p G) (-ν)
  have hχ : χ * borelTorusTwist hT ν * borelTorusTwist hT (-ν) = χ := by
    ext m
    simp only [MonoidHom.mul_apply, Units.val_mul, borelTorusTwist, MonoidHom.comp_apply,
      coe_borelHeightCharacterHom, borelHeightCharacter_neg]
    rw [mul_assoc, mul_inv_cancel₀ (borelHeightCharacter_ne_zero _ _), mul_one]
  rwa [hχ] at h

section Intertwining

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

/-- **The intertwining integral of a flat family.** Under the hypotheses of
`isBorelInducedLaw_borelIntertwiningIntegral`, if `f` satisfies the induced law for `M` and `χ`
and `F` is the flat family through `f`, then `I_w (F ν)` satisfies the induced law for
`χ' |·|^{wν}`, where `χ'` is the conjugate of `χ` by `s(P_w)` and `(wν)ᵢ = ν_{w⁻¹ i}`. -/
theorem isBorelInducedLaw_borelIntertwiningIntegral_flat {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (hM : M ≤ borelPreimage p) (hT : M ≤ borelTorusPreimage p)
    (w : Equiv.Perm (Fin r)) {χ χ' : M →* ℂˣ}
    (hχ : IsConjugateCharacter (s (GroupScheme.GeneralLinear.permGL K w)) χ χ')
    {f : E → ℂ} (hf : IsBorelInducedLaw p U M hM χ f) {F : (Fin r → ℂ) → E → ℂ}
    (hF : IsFlatBorelFamily p f F) (ν : Fin r → ℂ) :
    IsBorelInducedLaw p U M hM (χ' * borelTorusTwist hT (fun i => ν (w⁻¹ i)))
      (borelIntertwiningIntegral U μ w (F ν)) :=
  isBorelInducedLaw_borelIntertwiningIntegral U hn hcent hpow l hl μ M hM hT w _ _
    (hχ.mul (isConjugateCharacter_borelTorusTwist hT hχ.fst (U.map_permGL w) ν)) (F ν)
    (isBorelInducedLaw_of_isFlatBorelFamily U hM hT hf hF ν)

/-- **The height-normalized intertwining integral keeps the induced law.** Under the hypotheses
of `isBorelInducedLaw_borelIntertwiningIntegral_flat`, the function
`g ↦ I_w (F ν) g / ∏ᵢ ‖tᵢ‖^{(wν)ᵢ}` (`t` an Iwasawa diagonal of `p(g)`) satisfies the induced
law for the conjugate character `χ'`; by `eq_borelHeightCharacter_mul_flatBorelFamily_neg`,
`I_w (F ν)` is the height character of `wν` times this function. -/
theorem isBorelInducedLaw_flatBorelFamily_borelIntertwiningIntegral {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)
    (μ : Measure (Adeles K)) [SigmaFinite μ] [μ.IsAddHaarMeasure]
    (hM : M ≤ borelPreimage p) (hT : M ≤ borelTorusPreimage p)
    (w : Equiv.Perm (Fin r)) {χ χ' : M →* ℂˣ}
    (hχ : IsConjugateCharacter (s (GroupScheme.GeneralLinear.permGL K w)) χ χ')
    {f : E → ℂ} (hf : IsBorelInducedLaw p U M hM χ f) {F : (Fin r → ℂ) → E → ℂ}
    (hF : IsFlatBorelFamily p f F) (ν : Fin r → ℂ) :
    IsBorelInducedLaw p U M hM χ'
      (flatBorelFamily p (borelIntertwiningIntegral U μ w (F ν)) (-fun i => ν (w⁻¹ i))) :=
  isBorelInducedLaw_flatBorelFamily_neg U hM hT
    (isBorelInducedLaw_borelIntertwiningIntegral_flat U hn hcent hpow l hl μ hM hT w hχ hf hF ν)

end Intertwining

end Twist

end Langlands.Covering.GenuineAutomorphic
