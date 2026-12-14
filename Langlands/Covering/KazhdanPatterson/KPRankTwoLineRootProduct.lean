import Langlands.Covering.KazhdanPatterson.KPRankTwoSpecialJacquet
import Langlands.Covering.KazhdanPatterson.KPLinearRootTraceCancellation

/-! # The product of two rank-one linear root traces -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.BlockShape BaseChange JacquetLanglands KTheory

attribute [local instance] trivialCoefficientAction LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n]

private theorem line_weyl (d : Fin 1 → Fˣ) : kpWeylDiscriminantFactor (diagonalUnits d) = 1 := by
  rw [kpWeylDiscriminantFactor, weylDiscriminant_diagonalUnits]
  simp

variable (χ : Fin 2 → Fˣ →* ℂˣ) (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ))

private theorem line_value (i : Fin 2) (d : Fin 1 → Fˣ) :
    kpLinearCharacter (rankTwoLinearFactors χ ho i) (diagonalUnits d) = (χ i (d 0) : ℂ) := by
  have he : diagonalUnits d = scalar (d 0) := by
    rw [← diagonalUnits_const_eq_scalar]
    exact congrArg diagonalUnits (funext fun j => congrArg d (Subsingleton.elim j 0))
  have ha : IsAdmissible (rankTwoLines χ i) := (rankTwoLineObject χ ho i).property.2.1
  have ht := hasCharacterValue_trace (rankTwoLines χ i) ha (scalar (d 0))
  have h : LinearMap.trace ℂ ℂ (rankTwoLines χ i (scalar (d 0))) = (χ i (d 0) : ℂ) := by
    change LinearMap.trace ℂ ℂ ((χ i (determinant (scalar (d 0) : GeneralLinear 1 F)) : ℂ) •
      (1 : Module.End ℂ ℂ)) = _
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one, map_smul]
    simp
  rw [h] at ht
  rw [he]
  exact kpLinearCharacter_eq (τ := rankTwoLinearFactors χ ho i) ht

variable (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : CentralTwoCocycle (GeneralLinear 1 F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin 1 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The normalized product in the singleton Jacquet character formula. -/
def rankTwoLineRootProduct (d : Fin 2 → Fˣ) : ℂ :=
  (kpCharacterLiftConstant F 2 n 0 : ℂ)⁻¹ *
    ∏ i : Fin 2, kpLinearRootTrace hn K H 0 ε (rankTwoLinearFactors χ ho i) (scalar (d i))

include hA hH hK

/-- For a line trivial on the roots of unity, all terms in the root sum agree. -/
theorem rankTwo_line_root_trace (i : Fin 2) (hz : ∀ z : rootsOfUnity n F, χ i z = 1) (a : Fˣ) :
    kpLinearRootTrace hn K H 0 ε (rankTwoLinearFactors χ ho i) (scalar a) = n * (χ i a : ℂ) := by
  let d := fun _ : Fin 1 => a
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  have hc : Fintype.card (rootsOfUnity n F) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).card_rootsOfUnity
  have hd : Function.Injective (d ^ n) := fun _ _ _ => Subsingleton.elim _ _
  rw [← diagonalUnits_const_eq_scalar, kpLinearRootTrace,
    kpSplit_finsum_star hn hζ hA K H 0 hH hK ε d hd (fun t => (kpWeylDiscriminantFactor t : ℂ) *
      kpLinearCharacter (rankTwoLinearFactors χ ho i) t), ← map_pow, line_weyl,
      finsum_eq_sum_of_fintype]
  simp [line_weyl, line_value, map_mul, hz, hc, d]

/-- The two sums and the rank-two normalization give the degree of the covered torus
representation times the product of the inducing characters. -/
theorem rankTwoLineRootProduct_eq (hz : ∀ i, ∀ z : rootsOfUnity n F, χ i z = 1) (d : Fin 2 → Fˣ) :
    rankTwoLineRootProduct χ ho hn K H ε d =
      ((powMonoidHom n : Fˣ →* Fˣ).range.index : ℂ) * ((χ 0 (d 0) : ℂ) * (χ 1 (d 1) : ℂ)) := by
  rw [rankTwoLineRootProduct, Fin.prod_univ_two,
    rankTwo_line_root_trace χ ho hn hζ hA K H hH hK ε 0 (hz 0),
    rankTwo_line_root_trace χ ho hn hζ hA K H hH hK ε 1 (hz 1), ← rankTwo_lift_index hn hζ]
  ring

omit hK in
/-- The blockwise star on a singleton Levi is the central section of the diagonal power. -/
theorem kpLeviStar_singletons {r : ℕ}
    (C : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (hC : ∀ t u : Fin 1 → Fˣ, C 1 (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (hσ : ∀ t u : Fin r → Fˣ, ((C r).pointwiseMul (determinantTwist H 0))
      (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u) (d : Fin r → Fˣ) :
    kpLeviStar hn C H 0 (singletons r) (singletonLevi F d) =
      (kpTorusPowerSection _ H 0 n hA hσ d).val := by
  have hl (a : Fˣ) : (kpTwistedStarMap hn (C 1) H 0 (scalar a)).left = 1 := by
    rw [← diagonalUnits_const_eq_scalar, kpTwistedStarMap_diagonalUnits hn hζ hA (C 1) H 0 hH hC _
      (fun _ _ _ => Subsingleton.elim _ _)]
    rfl
  apply Subtype.ext
  rw [kpTorusPowerSection_apply_coe]
  change (⟨∏ i : Fin r, (kpTwistedStarMap hn (C 1) H 0 (scalar (d i))).left,
    (singletons r).leviEmbedding F (singletonLevi F d ^ n)⟩ : ((C r).pointwiseMul (determinantTwist H 0)).Extension) = _
  simp only [← map_pow, leviEmbedding_singletonLevi_eq_diagonalUnits, hl, Finset.prod_const_one]
  rfl

end Langlands.KazhdanPatterson
