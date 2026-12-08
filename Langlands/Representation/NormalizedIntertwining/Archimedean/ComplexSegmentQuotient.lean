import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv
import Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviComplexStandard
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs
import Langlands.Representation.Archimedean.ComplexStandardDeterminantTwist
import Langlands.Representation.Archimedean.ComplexStandardDualityProof
import Langlands.Representation.Archimedean.ComplexLanglandsQuotientReduction
import Langlands.Representation.Archimedean.ComplexLinkedLanglandsQuotientDuality

/-!
# The segment quotients `J(δ, a, a + k)` of `GL_N(ℂ)` as character blocks

A discrete series block `δ` of `GL_d(ℂ)` has `d = 1`: it is a unitary character `χ` of `ℂˣ`.
The segment quotient `J(δ, a, a + k)` of `δ[a + k] × ⋯ × δ[a]` is realized by the block spanned
by the character `ψ(g) = χ(det g) |det g|_ℂ^{a + k/2}` of `GL_{k+1}(ℂ)`. The quotient map
pairs the standard module against `ψ⁻¹`, which lies in the standard module of the inverse
characters, with the Library's duality pairing of complex standard modules. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
  Langlands.Archimedean.ComplexDeterminantTwist

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The block of a determinant character -/

section CharacterBlock

variable {n : ℕ} (η : ℂˣ →ₜ* ℂˣ)

/-- The one-dimensional representation `g ↦ η(det g)` of `GL_n(ℂ)` on `ℂ`. -/
def detCharacterRepresentation : Langlands.GeneralLinear n ℂ →* (ℂ →L[ℂ] ℂ) where
  toFun g := detCharacter η g • ContinuousLinearMap.id ℂ ℂ
  map_one' := by
    refine ContinuousLinearMap.ext fun v => ?_
    change detCharacter η 1 • v = v
    rw [detCharacter_one, one_smul]
  map_mul' g h := by
    refine ContinuousLinearMap.ext fun v => ?_
    change detCharacter η (g * h) • v = detCharacter η g • (detCharacter η h • v)
    rw [detCharacter_mul, mul_smul]

/-- A determinant character has moderate growth. -/
theorem exists_norm_detCharacter_le :
    ∃ (C : ℝ) (k : ℕ), ∀ g : Langlands.GeneralLinear n ℂ,
      ‖detCharacter η g‖ ≤ C * unitHeight (A := Matrix (Fin n) (Fin n) ℂ) g ^ k := by
  have hcont : Continuous (detCharacter (n := n) η) := (contMDiff_detCharacter η).continuous
  have hR : IsContinuousRepresentation (detCharacterRepresentation (n := n) η) := by
    change Continuous fun p : Langlands.GeneralLinear n ℂ × ℂ => detCharacter η p.1 • p.2
    exact (hcont.comp continuous_fst).smul continuous_snd
  obtain ⟨C, d, -, hb⟩ := exists_norm_le_unitHeight_pow ℂ n _ hR
  refine ⟨C, d, fun g => ?_⟩
  calc ‖detCharacter η g‖ = ‖detCharacterRepresentation η g 1‖ := by
        change _ = ‖detCharacter η g • (1 : ℂ)‖
        rw [smul_eq_mul, mul_one]
    _ ≤ ‖detCharacterRepresentation η g‖ * ‖(1 : ℂ)‖ :=
        (detCharacterRepresentation η g).le_opNorm 1
    _ = ‖detCharacterRepresentation η g‖ := by rw [norm_one, mul_one]
    _ ≤ _ := hb g

/-- Right translation multiplies a determinant character by its value. -/
theorem rightTranslation_detCharacter (g : Langlands.GeneralLinear n ℂ) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ) g (detCharacter (n := n) η) =
      detCharacter η g • detCharacter η := by
  funext h
  change detCharacter η (h * g) = detCharacter η g * detCharacter η h
  rw [detCharacter_mul, mul_comm]

/-- The right derivative of a determinant character is its derivative at `1` times the
character. -/
theorem rightDerivative_detCharacter (X : Matrix (Fin n) (Fin n) ℂ) :
    rightDerivative (matrixModel ℂ n) X (detCharacter (n := n) η) =
      rightDerivative (matrixModel ℂ n) X (detCharacter (n := n) η) 1 • detCharacter η := by
  funext g
  have h := rightDerivative_mul_left_of_eq (F := ℂ) (N := n) (contMDiff_detCharacter η)
    (a := g) (c := detCharacter η g) (fun h => detCharacter_mul η g h) X 1
  rw [mul_one] at h
  rw [h, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A determinant character is `K`-finite for every subgroup `K`: its translates are
multiples of it. -/
theorem detCharacter_mem_kFiniteVectors (K : Subgroup (Langlands.GeneralLinear n ℂ)) :
    detCharacter (n := n) η ∈
      kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ)) K := by
  rw [mem_kFiniteVectors_iff]
  have hle : Submodule.span ℂ (Set.range fun k : K =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n ℂ) (k : Langlands.GeneralLinear n ℂ)
        (detCharacter (n := n) η)) ≤ ℂ ∙ detCharacter (n := n) η := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe]
    beta_reduce
    rw [rightTranslation_detCharacter]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.finiteDimensional_of_le hle

/-- The block spanned by the determinant character `g ↦ η(det g)` of `GL_n(ℂ)`. -/
def characterBlock : Block ℂ n where
  space := ℂ ∙ detCharacter (n := n) η
  smooth f hf := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp
      (contMDiff_detCharacter η)
  translate g f hf := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [map_smul, rightTranslation_detCharacter, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  derivative X f hf := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    rw [rightDerivative_smul (contMDiff_detCharacter η), rightDerivative_detCharacter,
      smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  moderateGrowth f hf := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    obtain ⟨C, k, hC⟩ := exists_norm_detCharacter_le (n := n) η
    refine ⟨‖c‖ * C, k, fun g => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg c)

/-- The character as a vector of the `(𝔤, K)`-module of its block. -/
def characterVector : (characterBlock (n := n) η).KFinite :=
  ⟨detCharacter η, Submodule.mem_inf.mpr
    ⟨Submodule.mem_span_singleton_self _, detCharacter_mem_kFiniteVectors η _⟩⟩

theorem coe_characterVector :
    ((characterVector (n := n) η : (characterBlock (n := n) η).KFinite) :
      Langlands.GeneralLinear n ℂ → ℂ) = detCharacter η :=
  rfl

theorem characterVector_ne_zero : characterVector (n := n) η ≠ 0 := fun h =>
  detCharacter_ne_zero η 1 (congrFun (congrArg Subtype.val h) 1)

/-- Every vector of the character block is a multiple of the character. -/
theorem exists_eq_smul_characterVector (f : (characterBlock (n := n) η).KFinite) :
    ∃ c : ℂ, f = c • characterVector η := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp f.2).1
  exact ⟨c, Subtype.ext hc.symm⟩

theorem gkRep_characterVector (k : Matrix.unitaryGroup (Fin n) ℂ) :
    (characterBlock (n := n) η).gkRep k (characterVector η) =
      detCharacter η (Unitary.toUnits k) • characterVector η := by
  apply Subtype.ext
  rw [Block.gkRep, kFiniteRep_apply_coe, coe_characterVector, rightTranslation_detCharacter]
  rfl

theorem gkLie_characterVector (X : Matrix (Fin n) (Fin n) ℂ) :
    (characterBlock (n := n) η).gkLie (1 ⊗ₜ[ℝ] X) (characterVector η) =
      rightDerivative (matrixModel ℂ n) X (detCharacter (n := n) η) 1 • characterVector η := by
  apply Subtype.ext
  rw [Block.gkLie, kFiniteLie_one_tmul_apply_coe, coe_characterVector]
  exact rightDerivative_detCharacter η X

/-- The `(𝔤, K)`-module of a character block is one-dimensional, hence irreducible and
admissible. -/
theorem characterBlock_isIrreducibleAdmissible :
    (characterBlock (n := n) η).IsIrreducibleAdmissible := by
  have hfd : FiniteDimensional ℂ (characterBlock (n := n) η).KFinite :=
    Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ detCharacter (n := n) η) inf_le_left
  refine ⟨⟨⟨⟨characterVector η, 0, characterVector_ne_zero η⟩⟩, fun W _ _ => ?_⟩,
    fun d τ _ => inferInstance⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨c, rfl⟩ := exists_eq_smul_characterVector η w
    have hc : c ≠ 0 := by
      rintro rfl
      exact hw0 (zero_smul _ _)
    have hψ : characterVector η ∈ W := by
      have h := W.smul_mem c⁻¹ hw
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
    rw [eq_top_iff]
    intro f _
    obtain ⟨a, rfl⟩ := exists_eq_smul_characterVector η f
    exact W.smul_mem a hψ

end CharacterBlock

/-! ### Quotients of standard modules onto character blocks -/

section StandardQuotient

variable {N : ℕ} (ds : List ComplexCharacterData) (η : ℂˣ →ₜ* ℂˣ)

/-- If the `i`-th character of `ds` is `z ↦ η(z) |z|_ℂ^{(N-1)/2 - i}` for every `i < N`, then
`η⁻¹ ∘ det` lies in the standard module of the inverse characters. -/
theorem detCharacter_inv_mem_kFiniteFunctions
    (hds : ∀ i < N, ∀ z : ℂˣ, complexPositionCharacter ds i z =
      (η z : ℂ) * ((‖(z : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2 - (i : ℂ))) :
    detCharacter (n := N) η⁻¹ ∈
      kFiniteFunctions (complexStandardModule N (ds.map complexCharacterDataInv))
        (unitaryCompact ℂ N) := by
  refine Submodule.mem_inf.mpr ⟨?_, detCharacter_mem_kFiniteVectors η⁻¹ _⟩
  rw [mem_principalSeries_iff]
  refine ⟨contMDiff_detCharacter η⁻¹, fun a u g => ?_⟩
  rw [detCharacter_borel, principalSeriesCharacter]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hinv := complexPositionCharacter_map_inv_mul ds i (a i)
  rw [hds i i.2 (a i)] at hinv
  rw [show ((η⁻¹ (a i) : ℂˣ) : ℂ) = ((η (a i) : ℂˣ) : ℂ)⁻¹ from Units.val_inv_eq_inv_val _]
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  linear_combination hinv

/-- Under the same hypothesis, the duality pairing against `η⁻¹ ∘ det` maps the standard
module of `ds` onto the character block of `η`. -/
theorem exists_characterBlock_quotient
    (hds : ∀ i < N, ∀ z : ℂˣ, complexPositionCharacter ds i z =
      (η z : ℂ) * ((‖(z : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2 - (i : ℂ))) :
    ∃ q : kFiniteFunctions (complexStandardModule N ds) (unitaryCompact ℂ N) →ₗ[ℂ]
        (characterBlock (n := N) η).KFinite,
      q ∈ HarishChandraPair.coefficientIntertwiners (complexStandardRep N ds)
        (complexStandardLie N ds) (characterBlock η).gkRep (characterBlock η).gkLie ∧
        Function.Surjective q := by
  obtain ⟨Q, hQK, hQL, hQnd⟩ := complexStandardDuality N ds (ds.map complexCharacterDataInv)
    fun i z => by
      rw [mul_comm]
      exact complexPositionCharacter_map_inv_mul ds i z
  let φK : kFiniteFunctions (complexStandardModule N (ds.map complexCharacterDataInv))
      (unitaryCompact ℂ N) :=
    ⟨detCharacter η⁻¹, detCharacter_inv_mem_kFiniteFunctions ds η hds⟩
  have hφK : φK ≠ 0 := fun h =>
    detCharacter_ne_zero η⁻¹ 1 (congrFun (congrArg Subtype.val h) 1)
  let q : kFiniteFunctions (complexStandardModule N ds) (unitaryCompact ℂ N) →ₗ[ℂ]
      (characterBlock (n := N) η).KFinite :=
    (Q.flip φK).smulRight (characterVector η)
  have hq : ∀ f, q f = Q f φK • characterVector η := fun _ => rfl
  refine ⟨q, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun k f => ?_, fun x f => ?_⟩,
    fun y => ?_⟩
  · have hφk : complexStandardRep N (ds.map complexCharacterDataInv) k φK =
        detCharacter η⁻¹ (Unitary.toUnits k) • φK :=
      Subtype.ext (rightTranslation_detCharacter η⁻¹ _)
    have h := hQK ⟨Unitary.toUnits k, k.2⟩ f φK (complexStandardRep N ds k f).2
      (complexStandardRep N (ds.map complexCharacterDataInv) k φK).2
    change Q (complexStandardRep N ds k f)
      (complexStandardRep N (ds.map complexCharacterDataInv) k φK) = Q f φK at h
    rw [hφk, map_smul, smul_eq_mul] at h
    rw [hq, hq, map_smul, gkRep_characterVector, smul_smul, ← h]
    congr 1
    linear_combination (-(Q (complexStandardRep N ds k f) φK)) *
      detCharacter_inv_mul η (Unitary.toUnits k)
  · induction x using TensorProduct.inductionOn with
    | tmul c X =>
      have hc : (c ⊗ₜ[ℝ] X : ℂ ⊗[ℝ] Matrix (Fin N) (Fin N) ℂ) = c • (1 ⊗ₜ X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hφX : complexStandardLie N (ds.map complexCharacterDataInv) (1 ⊗ₜ X) φK =
          rightDerivative (matrixModel ℂ N) X (detCharacter (n := N) η⁻¹) 1 • φK :=
        Subtype.ext ((principalSeriesLie_one_tmul_apply_coe ℂ N _ X φK).trans
          (rightDerivative_detCharacter η⁻¹ X))
      have h := ComplexLinkedLanglandsQuotientDuality.pairing_lie Q hQL (1 ⊗ₜ X) f φK
      rw [hφX, map_smul, smul_eq_mul, rightDerivative_detCharacter_inv] at h
      rw [hc, map_smul (complexStandardLie N ds) c, map_smul (characterBlock η).gkLie c,
        LinearMap.smul_apply, LinearMap.smul_apply,
        map_smul q, hq, hq, map_smul, gkLie_characterVector]
      simp only [smul_smul]
      congr 1
      linear_combination c * h
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  · obtain ⟨c, rfl⟩ := exists_eq_smul_characterVector η y
    obtain ⟨f₀, hf₀⟩ := hQnd φK hφK
    refine ⟨(c / Q f₀ φK) • f₀, ?_⟩
    rw [hq, map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ c hf₀]

end StandardQuotient

/-! ### The complex segment quotients -/

/-- For `GL_N(ℂ)`, every segment quotient `J(δ, a, a + k)` of a discrete series block `δ` is
realized by a block: the character block of `z ↦ χ(z) |z|_ℂ^{a + k/2}` composed with `det`,
where `δ` has parameter `χ`. -/
theorem complexSegmentQuotientExistence :
    SegmentQuotientExistenceFor ℂ complexParameterSystem := by
  intro d hd δ hδ ⟨t, x₀, hpar, hdisc, _⟩ k a
  obtain rfl : d = 1 := hpar.1.symm
  let s : Fin (repeatedShape k 1 hd (rfl : (k + 1) * 1 = (k + 1) * 1)).length → ℂ :=
    fun c => ((a + k - (c : ℕ) : ℝ) : ℂ)
  let x : Fin (repeatedShape k 1 hd (rfl : (k + 1) * 1 = (k + 1) * 1)).length →
      ComplexCharacterData :=
    fun _ => x₀
  obtain ⟨ds, hds⟩ : ∃ ds, ds = LeviTensor.complexTwistedList x s := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := LeviTensor.exists_complexInducedEquiv
    (B := repeatedShape k 1 hd rfl) (fun _ => δ) s x (fun _ => hδ) (fun _ => hpar) ds hds
  have hχ : ∀ i < (k + 1) * 1, ∀ z : ℂˣ, complexPositionCharacter ds i z =
      ((characterOfParams (ComplexCharacterData.weight x₀)
          (ComplexCharacterData.exponent x₀ + ((a + k / 2 : ℝ) : ℂ))).character z : ℂ) *
        ((‖(z : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ) : ℂ) ^
          (((((k + 1) * 1 : ℕ) : ℂ) - 1) / 2 - (i : ℂ)) := by
    intro i hi z
    have hr : ((‖(z : ℂ)‖ ^ Module.finrank ℝ ℂ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.mpr z.ne_zero)
    have hlen : i < ds.length := by
      rw [hds, LeviTensor.complexTwistedList, List.length_ofFn]
      change i < k + 1
      omega
    rw [ComplexPermutation.complexPositionCharacter_eq_get ds i hlen]
    subst hds
    simp only [LeviTensor.complexTwistedList, List.get_eq_getElem, List.getElem_ofFn]
    rw [LeviTensor.character_complexTwist, LeviTensor.character_complexTwist, mul_assoc,
      ← Complex.cpow_add _ _ hr]
    congr 2
    simp only [s]
    push_cast
    ring
  obtain ⟨q, hq, hsurj⟩ := exists_characterBlock_quotient ds _ hχ
  obtain ⟨heK, heL⟩ :=
    HarishChandraPair.mem_coefficientIntertwiners.mp (LeviTensor.symm_mem_coefficientIntertwiners e he)
  obtain ⟨hqK, hqL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hq
  refine ⟨_, characterBlock_isIrreducibleAdmissible _, q ∘ₗ e.symm.toLinearMap,
    HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun g f => ?_, fun X f => ?_⟩,
    hsurj.comp e.symm.surjective⟩
  · simp only [LinearMap.comp_apply]
    rw [heK, hqK]
  · simp only [LinearMap.comp_apply]
    rw [heL, hqL]

end Langlands.NormalizedIntertwining.Archimedean
