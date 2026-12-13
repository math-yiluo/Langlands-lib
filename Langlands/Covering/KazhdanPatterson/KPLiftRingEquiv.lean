import Langlands.Covering.KazhdanPatterson.KPStarSignRingEquiv
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.LocalField.RingEquivTransport
import Langlands.JacquetLanglands.LocalGroupChange
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Transport of the metaplectic lift identity under local field isomorphisms -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection sectionMap projection_sectionMap inl_injective)
open JacquetLanglands (IsRegularSemisimple)

attribute [local instance] trivialCoefficientAction

variable {F E : Type} [Field F] [Field E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (e : F ≃+* E) (he : Continuous e) (he' : Continuous e.symm)
  {r n : ℕ}

include he he' in
theorem kpCharacterLiftConstant_ringEquiv (r n : ℕ) (c : ℤ) :
    kpCharacterLiftConstant E r n c = kpCharacterLiftConstant F r n c := by
  have h (m : ℕ) : LocalField.residueNormalizedAbsoluteValue E (m : E) =
      LocalField.residueNormalizedAbsoluteValue F (m : F) := by
    rw [← map_natCast e m, LocalField.residueNormalizedAbsoluteValue_map e he he']
  simp only [kpCharacterLiftConstant, kpLocalDegreeFactor, h]

include he he' in
theorem kpWeylDiscriminantFactor_ringEquiv (g : GeneralLinear r F) :
    kpWeylDiscriminantFactor (generalLinearRingEquiv e g) = kpWeylDiscriminantFactor g := by
  rw [kpWeylDiscriminantFactor, kpWeylDiscriminantFactor, generalLinearRingEquiv_eq_map,
    ← BaseChange.map_weylDiscriminant]
  exact congrArg Real.sqrt (LocalField.residueNormalizedAbsoluteValue_map e he he' _)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
private theorem regular_ringEquiv (g : GeneralLinear r F) :
    IsRegularSemisimple (generalLinearRingEquiv e g) ↔ IsRegularSemisimple g := by
  unfold IsRegularSemisimple
  change ((g : Matrix (Fin r) (Fin r) F).map e.toRingHom).charpoly.Separable ↔ _
  rw [Matrix.charpoly_map, Polynomial.separable_map]

variable [CharZero F] [CharZero E]
  (μ : rootsOfUnity n F ≃* rootsOfUnity n E)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E] in
private theorem sign_root_map (hn : Even n) (x : ℤˣ) :
    μ (kpSignRootOfUnity (F := F) hn x) = kpSignRootOfUnity hn x := by
  rcases Int.units_eq_one_or x with rfl | rfl
  · rw [map_one, map_one, map_one]
  let a := kpSignRootOfUnity (F := F) hn (-1)
  have ha : a ≠ 1 := by
    intro h
    have heq : ((-1 : ℤ) : F) = 1 := congrArg (fun u : rootsOfUnity n F => ((u : Fˣ) : F)) h
    norm_num at heq
  have hsq : μ a ^ 2 = 1 := by
    rw [← map_pow]
    dsimp only [a]
    rw [← map_pow, Int.units_sq, map_one, map_one]
  have hsq' : ((μ a : Eˣ) : E) ^ 2 = 1 := congrArg (fun u : rootsOfUnity n E => ((u : Eˣ) : E)) hsq
  rcases sq_eq_one_iff.mp hsq' with h | h
  · exact False.elim (ha (μ.injective ((show μ a = 1 from Subtype.ext (Units.ext h)).trans
      (map_one μ).symm)))
  apply Subtype.ext
  apply Units.ext
  change ((μ a : Eˣ) : E) = ((-1 : ℤ) : E)
  rw [h, Int.cast_neg, Int.cast_one]

variable (hn : (n : F) ≠ 0) (hn' : (n : E) ≠ 0)
  (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (K' : CentralTwoCocycle (GeneralLinear r E) (rootsOfUnity n E))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (H' : Eˣ →* Eˣ →* rootsOfUnity n E) (c : ℤ)

local notation "G" => K.pointwiseMul (determinantTwist H c)
local notation "G'" => K'.pointwiseMul (determinantTwist H' c)

variable (hH : ∀ a b, H' (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) = μ (H a b))
  (Φ : ((K.pointwiseMul (determinantTwist H c))).Extension ≃* ((K'.pointwiseMul (determinantTwist H' c))).Extension)
  (hp : ∀ y, projection (K'.pointwiseMul (determinantTwist H' c)) (Φ y) = generalLinearRingEquiv e (projection (K.pointwiseMul (determinantTwist H c)) y))
  (hi : ∀ a, Φ (inl (K.pointwiseMul (determinantTwist H c)) a) = inl (K'.pointwiseMul (determinantTwist H' c)) (μ a))

include hH hp hi in
/-- The corrected star is intrinsic under transport of the extension and the pairing. -/
theorem kpTwistedStarMap_ringEquiv (x : GeneralLinear r F) :
    Φ (kpTwistedStarMap hn K H c x) = kpTwistedStarMap hn' K' H' c (generalLinearRingEquiv e x) := by
  have hcorr : kpDeterminantStarCorrection H' c (generalLinearRingEquiv e x) =
      μ (kpDeterminantStarCorrection H c x) := by
    rw [kpDeterminantStarCorrection, kpDeterminantStarCorrection, generalLinearRingEquiv_eq_map,
      Matrix.GeneralLinearGroup.map_det, map_zpow]
    exact congrArg (fun a => a ^ (-(c * ((n * (n - 1) / 2 : ℕ) : ℤ)))) (hH _ _)
  have hpow : Φ (kpNthPowerLift G n x) = kpNthPowerLift G' n (generalLinearRingEquiv e x) := by
    rw [kpNthPowerLift, map_pow, pow_eq_kpNthPowerLift _ (fun a => Subtype.ext a.property), hp,
      projection_sectionMap]
  rw [kpTwistedStarMap, kpTwistedStarMap, map_mul, hi, hcorr]
  congr 1
  unfold kpStarMap
  by_cases hn2 : Even n
  · rw [dite_eq_left hn2, dite_eq_left hn2, map_mul, hi, hpow, sign_root_map,
      kpStarSign_ringEquiv F E e r x]
  · rw [dite_eq_right hn2, dite_eq_right hn2, hpow]

omit [CharZero F] in
/-- On a power fibre the coefficient ratio is the quotient of stars in the extension. -/
theorem inl_kpTwistedStarLiftRatio {x t : GeneralLinear r F} (ht : t ^ n = x ^ n) :
    inl G (kpTwistedStarLiftRatio hn K H c x t) =
      kpTwistedStarMap hn K H c x * (kpTwistedStarMap hn K H c t)⁻¹ := by
  let y := kpTwistedStarMap hn K H c x * (kpTwistedStarMap hn K H c t)⁻¹
  have hy : y.right = 1 := by
    change projection G y = 1
    dsimp only [y]
    rw [map_mul, map_inv, projection_kpTwistedStarMap,
      projection_kpTwistedStarMap, ht, mul_inv_cancel]
  change inl G y.left = y
  conv_rhs => rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap G y, hy]
  exact (mul_one _).symm

include hH hp hi in
theorem kpTwistedStarLiftRatio_ringEquiv {x t : GeneralLinear r F} (ht : t ^ n = x ^ n) :
    kpTwistedStarLiftRatio hn' K' H' c (generalLinearRingEquiv e x) (generalLinearRingEquiv e t) =
      μ (kpTwistedStarLiftRatio hn K H c x t) := by
  have ht' : generalLinearRingEquiv e t ^ n = generalLinearRingEquiv e x ^ n := by
    rw [← map_pow, ← map_pow, ht]
  apply inl_injective G'
  rw [← hi, inl_kpTwistedStarLiftRatio hn K H c ht, inl_kpTwistedStarLiftRatio hn' K' H' c ht',
    map_mul, map_inv, kpTwistedStarMap_ringEquiv e μ hn hn' K K' H H' c hH Φ hp hi,
    kpTwistedStarMap_ringEquiv e μ hn hn' K K' H H' c hH Φ hp hi]

/-- Pullback of a lift through an isomorphism of local fields and a compatible
isomorphism of the two covers. -/
def KPLiftRingEquivStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
    (e : F ≃+* E), Continuous e → Continuous e.symm →
  ∀ (r n : ℕ) (μ : rootsOfUnity n F ≃* rootsOfUnity n E)
    (hn : (n : F) ≠ 0) (hn' : (n : E) ≠ 0)
    (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (K' : CentralTwoCocycle (GeneralLinear r E) (rootsOfUnity n E))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (H' : Eˣ →* Eˣ →* rootsOfUnity n E) (c : ℤ),
    (∀ a b, H' (Units.map e.toMonoidHom a) (Units.map e.toMonoidHom b) = μ (H a b)) →
    let σ := K.pointwiseMul (determinantTwist H c)
    let τ := K'.pointwiseMul (determinantTwist H' c)
    ∀ (D : LocalSplitData (projection σ)) (D' : LocalSplitData (projection τ))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ε' : FaithfulCoefficientCharacter (rootsOfUnity n E)),
      (∀ a, ε'.val (μ a) = ε.val a) →
      letI := D.topology
      letI := D'.topology
      ∀ Φ : σ.Extension ≃ₜ* τ.Extension,
        (∀ y, projection τ (Φ y) = generalLinearRingEquiv e (projection σ y)) →
        (∀ a, Φ (inl σ a) = inl τ (μ a)) →
      ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (ρ : Representation ℂ τ.Extension V) (π : Representation ℂ (GeneralLinear r E) W),
        IsKPCharacterLift hn' K' H' c D' ε' ρ π →
        IsKPCharacterLift hn K H c D ε (ρ.comp Φ.toMonoidHom)
          (π.comp (generalLinearRingEquiv e).toMonoidHom)

/-- The bijection on each power fibre preserves the star quotient, the Weyl
discriminant and the local normalization. -/
theorem kpLiftRingEquiv : KPLiftRingEquivStatement := by
  intro F E _ _ _ _ _ _ _ _ _ _ e he he' r n μ hn hn' K K' H H' c hH σ τ D D' ε ε' hε
  let : TopologicalSpace σ.Extension := D.topology
  let : TopologicalSpace τ.Extension := D'.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : IsTopologicalGroup τ.Extension := D'.isTopologicalGroup
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space E := LocalFieldTopology.t2Space E
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : T2Space (GeneralLinear r E) := LocalFieldTopology.generalLinear_t2Space E r
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace (GeneralLinear r E) := LocalFieldTopology.generalLinear_locallyCompactSpace E r
  let : TotallyDisconnectedSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let : TotallyDisconnectedSpace (GeneralLinear r E) :=
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace E r
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : T2Space τ.Extension := D'.t2Space
  let : LocallyCompactSpace τ.Extension := D'.locallyCompactSpace
  let : TotallyDisconnectedSpace τ.Extension := D'.totallyDisconnectedSpace
  intro Φ hp hi V W _ _ _ _ ρ π hl
  obtain ⟨hirr, hg, hirr', hadm, ha, hv⟩ := hl
  let j : GeneralLinear r F ≃ₜ* GeneralLinear r E := generalLinearContinuousEquiv e he he'
  let k : GeneralLinear r F ≃* GeneralLinear r E := generalLinearRingEquiv e
  refine ⟨(isIrreducible_comp_continuousMulEquiv_iff ρ Φ).mpr hirr, ?_,
    (isIrreducible_comp_continuousMulEquiv_iff π j).mpr hirr',
    isAdmissible_comp_continuousMulEquiv ρ Φ hadm, isAdmissible_comp_continuousMulEquiv π j ha, ?_⟩
  · intro a v
    change ρ (Φ (inl σ a)) v = _
    rw [hi, hg, hε]
  · intro x hx
    have hx' : IsRegularSemisimple (k x ^ n) := by
      rw [← map_pow]
      exact (regular_ringEquiv e _).mpr hx
    obtain ⟨a, b, hc, hb, hid⟩ := hv (k x) hx'
    refine ⟨a, fun t => b (k t), ?_, ?_, ?_⟩
    · apply JacquetLanglands.HasCharacterValue.comp_equiv Φ
      have hm := kpTwistedStarMap_ringEquiv e μ hn hn' K K' H H' c hH Φ.toMulEquiv hp hi x
      change Φ _ = _ at hm
      rw [hm]
      exact hc
    · intro t ht
      exact (hb (k t) (by rw [← map_pow, ← map_pow, ht])).comp_equiv j
    · rw [← map_pow, kpWeylDiscriminantFactor_ringEquiv e he he',
        kpCharacterLiftConstant_ringEquiv e he he'] at hid
      rw [hid]
      congr 1
      symm
      apply finsum_eq_of_bijective k k.bijective
      intro t
      classical
      rw [finsum_eq_if, finsum_eq_if, ← map_pow]
      simp only [k.injective.eq_iff]
      by_cases ht : t ^ n = x ^ n
      · have hq := kpTwistedStarLiftRatio_ringEquiv e μ hn hn' K K' H H' c hH Φ.toMulEquiv hp hi ht
        dsimp only [k]
        rw [ite_eq_left ht, ite_eq_left ht, kpWeylDiscriminantFactor_ringEquiv e he he', hq, hε]
      · rw [ite_eq_right ht, ite_eq_right ht]

end Langlands.KazhdanPatterson
