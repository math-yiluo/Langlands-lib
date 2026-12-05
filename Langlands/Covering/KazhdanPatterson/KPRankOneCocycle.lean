import Langlands.Covering.KazhdanPatterson.KPRankOneOuter
import Langlands.Covering.KazhdanPatterson.KPRankOneLocalIdentity

/-! # The rank-one Weyl composition law of the canonical scalar maps -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation transvectionUnit upperUnipotent)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits exponent torus)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)
open Conductor.UnramifiedPrincipalSeries (ord valuation_eq_pow_ord)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

section Factors

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

include hϖ in
/-- The normalized absolute value of a uniformizing element is the inverse residue cardinality. -/
theorem residueAbs_uniformizer_eq_inv_card :
    absF (ϖ : F) = ((LocalField.residueCardinality F : ℝ))⁻¹ := by
  have h1 : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (𝒱 (ϖ : F)) = WithZero.exp (-1) :=
    AllField.RankinSelberg.discreteValuation_of_isUniformizingElement hϖ
  rw [LocalField.residueNormalizedAbsoluteValue_of_ne_zero F ϖ.ne_zero]
  have h2 : FML.normalizedMultiplicativeValuation F (ϖ : F) = WithZero.exp (-1) := h1
  rw [h2, WithZero.log_exp, zpow_neg_one]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The reciprocal Euler factor of a character whose triviality on units is equivalent to `P`. -/
theorem kpInverseTateFactor_eq_ite_of_iff (η : Fˣ →* ℂˣ) (P : Prop) [Decidable P]
    (hiff : (∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = 1) ↔ P) :
    kpInverseTateFactor ϖ η = if P then 1 - (η ϖ : ℂ) else 1 := by
  have hiff' : (∀ a ∈ FML.unitGroup F, η a = 1) ↔ P := by
    rw [← hiff]
    exact ⟨fun h a ha => h a ((Valuation.mem_unitGroup_iff _ _ _).mpr ha),
      fun h a ha => h a ((Valuation.mem_unitGroup_iff _ _ _).mp ha)⟩
  unfold kpInverseTateFactor
  by_cases h : P
  · rw [ite_eq_left (hiff'.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff'.mp h')), ite_eq_right h]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
open Classical in
/-- The reciprocal Euler factor of a character agreeing with `χ₀` on units. -/
theorem kpInverseTateFactor_eq_ite (η χ₀ : Fˣ →* ℂˣ)
    (hηχ : ∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = χ₀ a) :
    kpInverseTateFactor ϖ η =
      if ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ₀ a = 1 then 1 - (η ϖ : ℂ) else 1 := by
  have hiff : (∀ a ∈ FML.unitGroup F, η a = 1) ↔ ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ₀ a = 1 := by
    constructor
    · intro h a ha
      rw [← hηχ a ha]
      exact h a ((Valuation.mem_unitGroup_iff _ _ _).mpr ha)
    · intro h a ha
      have ha' := (Valuation.mem_unitGroup_iff _ _ _).mp ha
      rw [hηχ a ha']
      exact h a ha'
  unfold kpInverseTateFactor
  by_cases h : ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ₀ a = 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

open Classical in
/-- The reciprocal Euler factor of the norm twist of a character agreeing with `χ₀` on units. -/
theorem kpInverseTateFactor_abs_mul_eq_ite (η χ₀ : Fˣ →* ℂˣ)
    (hηχ : ∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = χ₀ a) :
    kpInverseTateFactor ϖ (kpAbsoluteValueCharacter F * η) =
      if ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ₀ a = 1 then 1 - (absF (ϖ : F) : ℂ) * (η ϖ : ℂ) else 1 := by
  rw [kpInverseTateFactor_eq_ite (kpAbsoluteValueCharacter F * η) χ₀ (fun a ha => by
    have habs : kpAbsoluteValueCharacter F a = 1 := by
      apply Units.ext
      rw [kpAbsoluteValueCharacter_apply, LocalField.residueNormalizedAbsoluteValue_unit F a
        ((Valuation.mem_unitGroup_iff _ _ _).mpr ha)]
      simp
    rw [MonoidHom.mul_apply, habs, one_mul, hηχ a ha])]
  rw [MonoidHom.mul_apply, Units.val_mul, kpAbsoluteValueCharacter_apply]

include hϖ in
/-- A continuous character is unramified exactly when its conductor is `0`. -/
theorem forall_unit_eq_one_iff_conductor_eq_zero (χ₀ : Fˣ →* ℂˣ) (hχ₀ : Continuous χ₀) :
    (∀ a : Fˣ, 𝒱 (a : F) = 1 → χ₀ a = 1) ↔
      (LocalFieldData.ofInstances F).multiplicativeConductor ⟨χ₀, hχ₀⟩ = 0 := by
  rw [← Nat.le_zero, ← LocalFieldData.multiplicativeTrivialAt_iff_conductor_le]
  constructor
  · intro h u hu
    exact h u ((mem_principalUnits_ofInstances_iff hϖ 0 u).mp hu).1
  · intro h a ha
    refine h a ((mem_principalUnits_ofInstances_iff hϖ 0 a).mpr ⟨ha, ?_⟩)
    rw [pow_zero]
    exact (Valuation.map_sub _ _ _).trans (max_le ha.le (map_one _).le)

end Factors

/-- The arithmetic of the rank-one constant: with `r = q⁻¹`, `E = 1 - T`, `E_Q = 1 - T⁻¹` and
    `d = 1 - r T^{±1}` in the unramified case (conductor `0`), and all equal to `1` otherwise,
    `d_Q d_X ε = a_s² ε E_Q I` for the value `E_Q I` of the outer integral. -/
theorem rankOne_constant_identity {u : Prop} [Decidable u] {fc n : ℕ} {r q m an : ℝ}
    (hq : 0 < q) (hr : r = q⁻¹) (hr1 : r < 1) (hm : 0 < m) (han : 0 < an) (hn : (n : ℝ) ≠ 0)
    (hu : u ↔ fc = 0) {T εi S I : ℂ} (hT : T ≠ 0)
    (hS : (1 - (r : ℂ)) * S = ((an * (r ^ max fc 1 * m) : ℝ) : ℂ))
    (hI : (if u then 1 - T⁻¹ else 1) * I =
      (if u then 1 - T⁻¹ else 1) * ((((1 - r) * m : ℝ) : ℂ) * ((if u then 1 - T else 1) * S)) +
        (if u then (((n : ℝ) * ((1 - r) * m) : ℝ) : ℂ) * ((((1 - r) * m * an / n : ℝ)) : ℂ)
          else 0)) :
    (if u then 1 - (r : ℂ) * T⁻¹ else 1) * (if u then 1 - (r : ℂ) * T else 1) * 1 * εi =
      1 * (((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹ : ℝ) : ℂ) *
        (εi * (if u then 1 - T⁻¹ else 1) * I) := by
  have hA : ((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹) *
      ((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹) = an⁻¹ * q ^ fc * (m⁻¹ * m⁻¹) := by
    have h1 := Real.mul_self_sqrt han.le
    have h2 := Real.mul_self_sqrt (pow_nonneg hq.le fc)
    calc ((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹) *
          ((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹) =
          (Real.sqrt an * Real.sqrt an)⁻¹ * (Real.sqrt (q ^ fc) * Real.sqrt (q ^ fc)) *
            (m⁻¹ * m⁻¹) := by ring
      _ = an⁻¹ * q ^ fc * (m⁻¹ * m⁻¹) := by rw [h1, h2]
  have hAC : (((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹ : ℝ) : ℂ) =
        ((an⁻¹ * q ^ fc * (m⁻¹ * m⁻¹) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hA]
  rw [show (1 : ℂ) * (((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹ : ℝ) : ℂ) *
        (εi * (if u then 1 - T⁻¹ else 1) * I) =
      εi * ((((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt an)⁻¹ * Real.sqrt (q ^ fc) * m⁻¹ : ℝ) : ℂ)) *
          ((if u then 1 - T⁻¹ else 1) * I) by ring, hAC, hI]
  have hr1' : (1 - (r : ℂ)) ≠ 0 := by
    intro h
    have : (r : ℂ) = 1 := (sub_eq_zero.mp h).symm
    have : r = 1 := by exact_mod_cast this
    linarith
  have hSval : S = ((an * (r ^ max fc 1 * m) : ℝ) : ℂ) / (1 - r) := by
    rw [eq_div_iff hr1', mul_comm]
    exact hS
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have han0 : (an : ℂ) ≠ 0 := by exact_mod_cast han.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [hSval]
  subst hr
  have hq1r : 1 < q := by
    have := (inv_lt_one₀ hq).mp hr1
    exact this
  have hq1 : (q : ℂ) - 1 ≠ 0 := by
    intro h
    have : (q : ℂ) = 1 := sub_eq_zero.mp h
    have : q = 1 := by exact_mod_cast this
    linarith
  have hsub : (1 : ℂ) - ((q⁻¹ : ℝ) : ℂ) = ((q : ℂ) - 1) / q := by
    push_cast
    field_simp
  by_cases h : u
  · have hfc : fc = 0 := hu.mp h
    subst hfc
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
    simp only [Nat.zero_max, pow_one, pow_zero]
    rw [hsub]
    push_cast
    field_simp
    ring
  · have hfc : fc ≠ 0 := fun h' => h (hu.mpr h')
    have hmax : max fc 1 = fc := max_eq_left (Nat.one_le_iff_ne_zero.mpr hfc)
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h, hmax,
      hsub]
    push_cast
    simp only [inv_pow]
    field_simp
    ring

section Cocycle

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ}
  {hn : (n : F) ≠ 0}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}
  {μF : @MeasureTheory.Measure F (borel F)}
  (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
  (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)

local notation "𝒱" => ValuativeRel.valuation F
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

omit [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem simpleSwap_mul_self {r : ℕ} (i : Fin r) : simpleSwap i * simpleSwap i = 1 :=
  Equiv.swap_mul_self _ _

include hσ in
/-- **The rank-one Weyl composition law.** For lifts `g₁, g₂` of the same simple reflection, the
    composite of the canonical scalar maps of `g₂` and of `g₁` satisfies the cleared cocycle
    relation with the Haar mass `m = μ(𝒪)`. The pairing `H` is skew and has radical `Fˣⁿ`. -/
theorem kpCanonicalCocycleAt_simpleSwap {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ n)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ v : Fˣ, v ^ n = a)
    (X : KPPrincipalSeriesCharacter σ D ε) (i : Fin s) {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = permutation (s + 1) F (simpleSwap i))
    (h₂ : projection σ g₂ = permutation (s + 1) F (simpleSwap i))
    (h₁₂ : projection σ (g₁ * g₂) = permutation (s + 1) F (simpleSwap i * simpleSwap i)) :
    KPCanonicalCocycleAt hμF hex (μF (FML.ringOfIntegers F : Set F)).toReal X h₁ h₂ h₁₂ := by
  classical
  let _ : MeasurableSpace F := borel F
  have : μF.IsAddHaarMeasure := hμF
  have : BorelSpace F := ⟨rfl⟩
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have : NeZero n := ⟨hn0⟩
  -- a vector with a nonzero value at the identity
  let _ : TopologicalSpace σ.Extension := D.topology
  obtain ⟨f₀, y₀, hf₀⟩ := X.exists_scalarValue_ne_zero hn
  let f := (X.principalSeries hn).obj.representation y₀ f₀
  have hf1 : X.scalarValue hn f 1 ≠ 0 := by
    rw [X.scalarValue_action hn y₀ 1 f₀, one_mul]
    exact hf₀
  -- test vectors
  obtain ⟨N₀, hN₀⟩ := X.exists_testVector hn hϖ f i
  choose! fN hfN using hN₀
  -- representatives of `Fˣ / Fˣⁿ`
  have hfin := (kpLocalUnitPowerIndex F n hn).2.1
  let Q := Fˣ ⧸ (powMonoidHom n : Fˣ →* Fˣ).range
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype Q := Fintype.ofFinite Q
  let R : Finset Fˣ := Finset.univ.image fun q : Q => q.out
  have hR : ∀ q : Q, ∃! ξ : Fˣ, ξ ∈ R ∧ (QuotientGroup.mk ξ : Q) = q := by
    intro q
    refine ⟨q.out, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), QuotientGroup.out_eq' q⟩, ?_⟩
    rintro ξ ⟨hξ, rfl⟩
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hξ
    rw [QuotientGroup.out_eq']
  have hRne : R.Nonempty := Finset.univ_nonempty.image _
  -- the levels
  set M : ℕ := N₀ + ∑ d ∈ R, (ord hϖ d).natAbs with hMdef
  let Nd : Fˣ → ℕ := fun d => ((M : ℤ) - ord hϖ d).toNat
  have hNd : ∀ d ∈ R, N₀ ≤ Nd d ∧ (M : ℤ) = Nd d + ord hϖ d := by
    intro d hd
    have h1 : (ord hϖ d).natAbs ≤ ∑ d ∈ R, (ord hϖ d).natAbs :=
      Finset.single_le_sum (f := fun d => (ord hϖ d).natAbs) (fun _ _ => Nat.zero_le _) hd
    have h3 : ord hϖ d ≤ ((ord hϖ d).natAbs : ℤ) := Int.le_natAbs
    have h4 : (M : ℤ) = N₀ + ((∑ d ∈ R, (ord hϖ d).natAbs : ℕ) : ℤ) := by
      rw [hMdef]
      push_cast
      ring
    have h1' : ((ord hϖ d).natAbs : ℤ) ≤ ((∑ d ∈ R, (ord hϖ d).natAbs : ℕ) : ℤ) := by
      exact_mod_cast h1
    constructor
    · show N₀ ≤ ((M : ℤ) - ord hϖ d).toNat
      omega
    · show (M : ℤ) = (((M : ℤ) - ord hϖ d).toNat : ℤ) + ord hϖ d
      omega
  have hM : N₀ ≤ M := Nat.le_add_right _ _
  -- the open set of parameters: regular, and in the chamber of the Weyl pullback
  obtain ⟨V, hVo, hVd, hVreg⟩ := exists_isOpen_dense_isKPRegular hϖ H c hA hσ hn0 X
  let W : Set (Fin (s + 1) → ℂˣ) := (fun z j => z ((simpleSwap i).symm j)) ⁻¹'
    kpUnramifiedConvergenceChamber hϖ (X.weylTwist h₂) H c hA hσ (simpleSwap i)
  have hcont : Continuous (fun (z : Fin (s + 1) → ℂˣ) (j : Fin (s + 1)) =>
      z ((simpleSwap i).symm j)) :=
    continuous_pi fun j => continuous_apply ((simpleSwap i).symm j)
  have hWo : IsOpen W :=
    (isOpen_kpUnramifiedConvergenceChamber hϖ (X.weylTwist h₂) H c hA hσ _).preimage hcont
  have hWne : W.Nonempty := by
    obtain ⟨z', hz'⟩ := kpUnramifiedConvergenceChamber_nonempty hϖ (X.weylTwist h₂) H c hA hσ
      (simpleSwap i) hn0
    refine ⟨fun j => z' (simpleSwap i j), ?_⟩
    simp only [W, Set.mem_preimage, Equiv.apply_symm_apply]
    exact hz'
  refine KPCanonicalCocycleAt.of_eqOn_open hμF hex _ X h₁ h₂ h₁₂ (hWo.inter hVo)
    (hVd.inter_open_nonempty W hWo hWne) ?_
  intro z hz u
  obtain ⟨a, ha⟩ := kpCanonicalScalarFamily_comp_eq_smul hμF hex X h₁ h₂ h₁₂ (simpleSwap_mul_self i)
    z (hVreg z hz.2)
  obtain ⟨hint, haval⟩ := kpRankOne_eq_integral_outer hμF hex hskew hrad X i h₁ h₂ f fN N₀ hfN hf1
    R hR hRne M Nd hNd hM z hz.1 a ha
  -- the composite is `a`, the lift of the identity acts by `ε(g₁ g₂)⁻¹`
  have h' : projection σ (g₁ * g₂) = permutation (s + 1) F 1 := by
    rw [h₁₂, simpleSwap_mul_self]
  rw [kpCanonicalScalarFamily_congr (hμF := hμF) hex h₁₂ h' rfl rfl (simpleSwap_mul_self i) z,
    kpCanonicalScalarFamily_one (hμF := hμF) hex X h' z u, ha u]
  rw [simpleSwap_mul_self, kpIntertwiningNormalizingDenominator_one,
    kpIntertwiningNormalizationScale_one, smul_smul, smul_smul]
  congr 1
  -- the characters
  set χ₀ := kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i.castSucc i.succ with hχ₀def
  set η := kpUnramifiedRootCharacters hϖ X H c hA hσ z i.castSucc i.succ with hηdef
  have hχ₀ : Continuous χ₀ := continuous_kpRootPowerCharacter σ H c hA hσ D hn X.centralCharacter
    (X.continuous_character.comp (continuous_subtype_val.subtype_mk _)) _ _
  have hηχ : ∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = χ₀ a := fun a ha =>
    kpUnramifiedRootCharacters_apply_unit hϖ H c hA hσ X z _ _ ha
  have habs1 : ∀ a : Fˣ, 𝒱 (a : F) = 1 → kpAbsoluteValueCharacter F a = 1 := fun a ha => by
    apply Units.ext
    rw [kpAbsoluteValueCharacter_apply, LocalField.residueNormalizedAbsoluteValue_unit F a
      ((Valuation.mem_unitGroup_iff _ _ _).mpr ha)]
    simp
  set unr : Prop := ∀ a : Fˣ, 𝒱 (a : F) = 1 → χ₀ a = 1 with hunrdef
  have hηunr : (∀ a : Fˣ, 𝒱 (a : F) = 1 → η a = 1) ↔ unr :=
    ⟨fun h a ha => (hηχ a ha) ▸ h a ha, fun h a ha => (hηχ a ha).trans (h a ha)⟩
  have hηinv : (∀ a : Fˣ, 𝒱 (a : F) = 1 → η⁻¹ a = 1) ↔ unr := by
    rw [← hηunr]
    simp only [MonoidHom.inv_apply, inv_eq_one]
  have hηabs : (∀ a : Fˣ, 𝒱 (a : F) = 1 → (kpAbsoluteValueCharacter F * η) a = 1) ↔ unr := by
    rw [← hηunr]
    refine forall_congr' fun a => imp_congr_right fun ha => ?_
    rw [MonoidHom.mul_apply, habs1 a ha, one_mul]
  have hηabsinv : (∀ a : Fˣ, 𝒱 (a : F) = 1 → (kpAbsoluteValueCharacter F * η⁻¹) a = 1) ↔ unr := by
    rw [← hηinv]
    refine forall_congr' fun a => imp_congr_right fun ha => ?_
    rw [MonoidHom.mul_apply, habs1 a ha, one_mul]
  have hηQ : kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ
      (fun j => z ((simpleSwap i).symm j)) i.castSucc i.succ = η⁻¹ :=
    kpUnramifiedRootCharacters_weylTwist_simpleReflection hϖ H c hA hσ X h₂ z
  have hk : i.castSucc.val + 1 = i.succ.val := by simp
  -- the normalizing denominators
  have hdX : kpIntertwiningNormalizingDenominator ϖ (simpleSwap i)
      (kpUnramifiedRootCharacters hϖ X H c hA hσ z) =
        if unr then 1 - (absF (ϖ : F) : ℂ) * (η ϖ : ℂ) else 1 := by
    have h := kpIntertwiningNormalizingDenominator_simpleReflection (ϖ := ϖ) hk
      (kpUnramifiedRootCharacters hϖ X H c hA hσ z)
    refine h.trans ?_
    rw [kpInverseTateFactor_eq_ite_of_iff _ unr hηabs, MonoidHom.mul_apply, Units.val_mul,
      kpAbsoluteValueCharacter_apply]
  have hdQ : kpIntertwiningNormalizingDenominator ϖ (simpleSwap i)
      (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ
        fun j => z ((simpleSwap i).symm j)) =
        if unr then 1 - (absF (ϖ : F) : ℂ) * (((η ϖ)⁻¹ : ℂˣ) : ℂ) else 1 := by
    have h := kpIntertwiningNormalizingDenominator_simpleReflection (ϖ := ϖ) hk
      (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ
        fun j => z ((simpleSwap i).symm j))
    refine h.trans ?_
    rw [hηQ, kpInverseTateFactor_eq_ite_of_iff _ unr hηabsinv, MonoidHom.mul_apply, Units.val_mul,
      kpAbsoluteValueCharacter_apply, MonoidHom.inv_apply]
  -- the normalization scales
  set fc := (LocalFieldData.ofInstances F).multiplicativeConductor ⟨χ₀, hχ₀⟩ with hfc
  set m : ℝ := (μF (FML.ringOfIntegers F : Set F)).toReal with hmdef
  have haX : kpIntertwiningNormalizationScale hn X H c hA hσ m (simpleSwap i) =
      (((Real.sqrt (absF (n : F)))⁻¹ * Real.sqrt ((LocalField.residueCardinality F : ℝ) ^ fc) *
        m⁻¹ : ℝ) : ℂ) := by
    have h := kpIntertwiningNormalizationScale_simpleReflection hn H c hA hσ hk X m hχ₀
    exact h
  have haQ : kpIntertwiningNormalizationScale hn (X.weylTwist h₂) H c hA hσ m (simpleSwap i) =
      (((Real.sqrt (absF (n : F)))⁻¹ * Real.sqrt ((LocalField.residueCardinality F : ℝ) ^ fc) *
        m⁻¹ : ℝ) : ℂ) := by
    have h := kpIntertwiningNormalizationScale_weylTwist_simpleReflection hn H c hA hσ hk X m h₂
    exact h.trans haX
  -- the reciprocal Euler factors of the integrals
  have hE : kpInverseTateFactor ϖ η = if unr then 1 - (η ϖ : ℂ) else 1 :=
    kpInverseTateFactor_eq_ite_of_iff η unr hηunr
  have hEQ : kpInverseTateFactor ϖ (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ
      (fun j => z ((simpleSwap i).symm j)) i.castSucc i.succ) =
        if unr then 1 - (((η ϖ)⁻¹ : ℂˣ) : ℂ) else 1 := by
    rw [hηQ, kpInverseTateFactor_eq_ite_of_iff _ unr hηinv, MonoidHom.inv_apply]
  -- the outer integral
  have hout := kpRankOne_mul_integral_outer hϖ μF χ₀ (kpInverseTateFactor ϖ η) (η ϖ) M hn0 hint
  have hV : ∀ k : ℕ, kpRankOneInnerValue ϖ n μF χ₀ (kpInverseTateFactor ϖ η) (η ϖ) M
      (1 - M + k) = kpInverseTateFactor ϖ η * ∫ p, (kpPowerUnitSet ϖ n (k + 1)).indicator
        (kpPowerClassWeight n χ₀) p ∂μF := by
    intro k
    unfold kpRankOneInnerValue
    rw [ite_eq_left (by omega)]
    have hk' : ((M : ℤ) + (1 - (M : ℤ) + (k : ℤ))).toNat = k + 1 := by omega
    rw [hk']
  rw [tsum_congr hV, tsum_mul_left] at hout
  set I := ∫ t, kpRankOneOuterIntegrand ϖ hϖ n μF χ₀ (kpInverseTateFactor ϖ η) (η ϖ) M t ∂μF
    with hIdef
  have hη₀ : ∀ ζ : Fˣ, ζ ^ n = 1 → χ₀ ζ = 1 := fun ζ hζ =>
    kpRootPowerCharacter_apply_of_pow_eq_one σ H c n hA hσ X.centralCharacter _ _ hζ
  have hC8 := one_sub_mul_tsum_integral_kpPowerUnitSet hϖ χ₀ μF hζ₀ hn hχ₀ hη₀
  have hunit := measureReal_unitPowerSet hϖ μF hn hζ₀.card_rootsOfUnity
  have hmb : μF.real (uniformizerBall ϖ 0) = m := by
    rw [uniformizerBall_zero]
    rfl
  have hmO : μF.real (FML.ringOfIntegers F : Set F) = m := rfl
  rw [hmb] at hout hC8
  rw [hunit, hmO, hE, ← hunrdef] at hout
  rw [hEQ] at haval
  rw [hdX, hdQ, haX, haQ, haval]
  simp only [Units.val_inv_eq_inv_val] at hout ⊢
  have hq : (0 : ℝ) < LocalField.residueCardinality F := by
    exact_mod_cast zero_lt_one.trans (LocalField.residueCardinality_gt_one F)
  have hm : 0 < m := by
    have hO : (FML.ringOfIntegers F : Set F) = uniformizerBall ϖ 0 := uniformizerBall_zero.symm
    rw [hmdef, hO]
    exact ENNReal.toReal_pos ((isOpen_uniformizerBall 0).measure_pos μF
      ⟨0, zero_mem_uniformizerBall 0⟩).ne' (isCompact_uniformizerBall 0).measure_lt_top.ne
  have han : 0 < absF (n : F) := (LocalField.residueNormalizedAbsoluteValue F).pos hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  exact rankOne_constant_identity (u := unr) hq (residueAbs_uniformizer_eq_inv_card hϖ)
    (residueAbs_uniformizer_lt_one hϖ) hm han hnR
    (forall_unit_eq_one_iff_conductor_eq_zero hϖ χ₀ hχ₀ : unr ↔ _) (Units.ne_zero _) hC8 hout

end Cocycle

end Langlands.KazhdanPatterson
