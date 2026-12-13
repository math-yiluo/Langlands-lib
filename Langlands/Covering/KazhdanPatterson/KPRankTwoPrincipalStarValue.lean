import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearPrincipal
import Langlands.BaseChange.WeylTorusConjugatorHeight

/-! # A pointwise criterion for lifts to ordinary principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa JacquetLanglands KTheory
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

/-- A root of a regular semisimple matrix in rank two is regular semisimple. -/
theorem rankTwo_regular_of_power {F : Type*} [Field F] {x : GeneralLinear 2 F} {n : ℕ}
    (hr : IsRegularSemisimple (x ^ n)) : IsRegularSemisimple x := by
  classical
  let E := (x ^ n).val.charpoly.SplittingField
  let φ : GeneralLinear 2 F →* GeneralLinear 2 E := Matrix.GeneralLinearGroup.map (algebraMap F E)
  have he : IsRegularSemisimple (φ x ^ n) := by
    rw [← map_pow]
    change ((x ^ n).val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact hr.map
  have hs : (φ x ^ n).val.charpoly.Splits := by
    rw [← map_pow]
    change ((x ^ n).val.map (algebraMap F E)).charpoly.Splits
    rw [Matrix.charpoly_map]
    exact Polynomial.SplittingField.splits _
  obtain ⟨w, d, _, hw⟩ := BaseChange.WeylTorus.exists_mul_eq_diagonal_mul _ he hs
  have hd : (w * φ x ^ n * w⁻¹).val = Matrix.diagonal d := by
    rw [Units.val_mul, Units.val_mul, hw, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨a, ha⟩ := Matrix.isUnit_diagonal.mp (hd ▸ (w * φ x ^ n * w⁻¹).isUnit)
  let u (i : Fin 2) := Units.map (Pi.evalMonoidHom (fun _ : Fin 2 => E) i) a
  have hu : φ x ^ n = w⁻¹ * diagonalUnits u * w := by
    have h : w * φ x ^ n * w⁻¹ = diagonalUnits u := by
      apply Units.ext
      simp only [diagonalUnits_val, u, Units.coe_map, Pi.evalMonoidHom_apply]
      exact hd.trans (congrArg Matrix.diagonal ha.symm)
    rw [← h]; group
  obtain ⟨b, hb, hi⟩ := rankTwo_split_of_regular_power (φ x) n he w u hu
  have hreg : IsRegularSemisimple (φ x) := by
    rw [hb]
    apply BaseChange.isRegularSemisimple_conj
    rw [kp_isRegularSemisimple_diagonalUnits_iff]
    exact fun i j hij => hi (show b i ^ n = b j ^ n by rw [hij])
  change (x.val.map (algebraMap F E)).charpoly.Separable at hreg
  rwa [Matrix.charpoly_map, Polynomial.separable_map] at hreg

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

open Classical in
/-- The predicted cover character value at the star of `x`, for an ordinary principal
series with characters `χ`. Only used when `x ^ n` is regular semisimple. -/
def IsRankTwoPrincipalStarValue (n : ℕ) (χ : Fin 2 → Fˣ →* ℂˣ) (x : GeneralLinear 2 F) (a : ℂ) : Prop :=
  (∀ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x = g⁻¹ * diagonalUnits d * g →
    Function.Injective (d ^ n) →
      (kpWeylDiscriminantFactor (x ^ n) : ℂ) * a =
        if (∀ z : rootsOfUnity n F, χ 0 z.val = 1) ∧ (∀ z : rootsOfUnity n F, χ 1 z.val = 1)
        then ((powMonoidHom n : Fˣ →* Fˣ).range.index : ℂ) * rankTwoWeylNumerator (χ 0) (χ 1) d
        else 0) ∧
  ((¬∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x ^ n = g⁻¹ * diagonalUnits d * g) → a = 0)

/-- There is at most one possible value on the regular power locus. -/
theorem IsRankTwoPrincipalStarValue.unique {χ : Fin 2 → Fˣ →* ℂˣ} {x : GeneralLinear 2 F}
    {a b : ℂ} (ha : IsRankTwoPrincipalStarValue n χ x a) (hb : IsRankTwoPrincipalStarValue n χ x b)
    (hr : IsRegularSemisimple (x ^ n)) : a = b := by
  by_cases hs : ∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x ^ n = g⁻¹ * diagonalUnits d * g
  · obtain ⟨g, d, he⟩ := hs
    obtain ⟨e, hx, hi⟩ := rankTwo_split_of_regular_power x n hr g d he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hr).ne')
      ((ha.1 g e hx hi).trans (hb.1 g e hx hi).symm)
  · exact (ha.2 hs).trans (hb.2 hs).symm

variable [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin 2 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (χ : Fin 2 → Fˣ →* ℂˣ) (hχ : ∀ i, IsOpen ((χ i).ker : Set Fˣ))

include hH hK hχ

/-- The ordinary character has this explicit star transform, including at nonsplit powers. -/
theorem rankTwoLinearPrincipal_transform :
    haveI := LocalFieldTopology.generalLinear_t2Space F 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    ∃ b : GeneralLinear 2 F → ℂ, ∀ x : GeneralLinear 2 F, IsRegularSemisimple (x ^ n) →
      (∀ t, t ^ n = x ^ n → HasCharacterValue (rankTwoLinearPrincipal χ)
        (rankTwoLinearPrincipal_admissible χ hχ) t (b t)) ∧
      IsRankTwoPrincipalStarValue n χ x (kpStarCharacterTransform hn K H 0 ε b x) := by
  obtain ⟨b, hb, hs, hz⟩ := rankTwoLinearPrincipal_character χ hχ
  refine ⟨b, fun x hr => ⟨fun t ht => hb t (rankTwo_regular_of_power (ht.symm ▸ hr)), ?_, ?_⟩⟩
  · intro g d hx hd
    subst x
    rw [kpStarCharacterTransform, mul_comm, div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hr).ne')]
    apply rankTwo_lift_sum_split hn hζ K H hH hK ε (χ 0) (χ 1) g d hd
      (fun t => (kpWeylDiscriminantFactor t : ℂ) * b t)
    intro u hu
    apply hs
    have hi : Function.Injective (u ^ n) := hu.symm ▸ hd
    exact fun i j hij => hi (show u i ^ n = u j ^ n by rw [hij])
  · intro hx
    have he := rankTwo_lift_sum_nonsplit x hx (fun t => (kpWeylDiscriminantFactor t : ℂ) * b t)
      (fun t => (ε.val (kpTwistedStarLiftRatio hn K H 0 x t) : ℂ))
      (fun t ht => hz t (right_ne_zero_of_mul ht))
    rw [kpStarCharacterTransform, he, mul_zero, zero_div]

/-- For an irreducible ordinary principal series, lifting is equivalent to the two
explicit character formulas on the cover, assuming genuineness and admissibility. -/
theorem isKPCharacterLift_rankTwoLinearPrincipal_iff
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0))))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (K.pointwiseMul (determinantTwist H 0)).Extension V)
    (hi : ρ.IsIrreducible)
    (hg : ∀ a v, ρ (inl (K.pointwiseMul (determinantTwist H 0)) a) v = (ε.val a : ℂ) • v)
    (hπ : (rankTwoLinearPrincipal χ).IsIrreducible) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ hρ : IsAdmissible ρ, IsKPCharacterLift hn K H 0 D ε ρ (rankTwoLinearPrincipal χ) ↔
      ∀ x : GeneralLinear 2 F, IsRegularSemisimple (x ^ n) →
        ∃ a : ℂ, HasCharacterValue ρ hρ (kpTwistedStarMap hn K H 0 x) a ∧
          IsRankTwoPrincipalStarValue n χ x a := by
  intro hρ
  obtain ⟨b, hb⟩ := rankTwoLinearPrincipal_transform hn hζ K H hH hK ε χ hχ
  constructor
  · intro h x hr
    exact ⟨_, h.hasCharacterValue_star hρ (rankTwoLinearPrincipal_admissible χ hχ) x hr b
      (hb x hr).1, (hb x hr).2⟩
  · intro h
    refine ⟨hi, hg, hπ, hρ, rankTwoLinearPrincipal_admissible χ hχ, ?_⟩
    intro x hr
    obtain ⟨a, ha, he⟩ := h x hr
    refine ⟨a, b, ha, (hb x hr).1, ?_⟩
    rw [he.unique (hb x hr).2 hr, kpStarCharacterTransform, mul_comm, div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hr).ne')]

end Langlands.KazhdanPatterson
