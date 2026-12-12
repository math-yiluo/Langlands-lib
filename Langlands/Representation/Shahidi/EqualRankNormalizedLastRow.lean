import Langlands.Representation.Shahidi.EqualRankPrincipalOrbitMass
import Langlands.Representation.Whittaker.MirabolicUnitTestProof
import Langlands.Representation.Whittaker.MirabolicQuotientMeasure

/-! # The last-row reduction with a normalized principal row test -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker
open RankinSelberg.LastRowReduction Whittaker.MirabolicUnitTest
open scoped ENNReal

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glLocallyCompact (d : ℕ) :
    LocallyCompactSpace (GeneralLinear d F.Carrier) := (T).generalLinearLocallyCompactSpace d
private local instance glSecondCountable (d : ℕ) :
    SecondCountableTopology (GeneralLinear d F.Carrier) := (T).generalLinearSecondCountableTopology d
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩
private local instance unipotentMeasurable (d : ℕ) :
    MeasurableSpace (upperUnipotent d F.Carrier) := borel _
private local instance unipotentBorel (d : ℕ) :
    BorelSpace (upperUnipotent d F.Carrier) := ⟨rfl⟩
private local instance quotientMeasurable (d : ℕ) :
    MeasurableSpace (LeftQuotient (upperUnipotent d F.Carrier)) := borel _
private local instance quotientBorel (d : ℕ) :
    BorelSpace (LeftQuotient (upperUnipotent d F.Carrier)) := ⟨rfl⟩

local notation "G[" d "]" => GeneralLinear d F.Carrier
local notation "U[" d "]" => upperUnipotent d F.Carrier
local notation "Q[" d "]" => LeftQuotient (upperUnipotent d F.Carrier)
local notation "K[" d "," j "]" => Conductor.principalLevelOpenSubgroup F.Carrier d j
local notation "O[" d "," j "]" =>
  compactOpenQuotientOrbit (GeneralLinear.upperUnipotent (d + 1) F.Carrier)
    (Conductor.principalLevelOpenSubgroup F.Carrier d j)
local notation "abv" => normalizedAbsoluteValue T

/-- The principal last-row indicator divided by the additive volume of
the row box. -/
def equalRankNormalizedLastRowTest (ν : AdditiveHaarMeasure F.Carrier) (d j : ℕ) :
    SchwartzBruhat (Fin (d + 1) → F.Carrier) :=
  ((equalRankPrincipalScalarMass F ν j ^ (d + 1) : ℝ) : ℂ)⁻¹ • equalRankLastRowIndicator F d j

theorem equalRankFirstRowTest_reverse_eq (ν : AdditiveHaarMeasure F.Carrier) (d j : ℕ)
    (x : Fin (d + 1) → F.Carrier) :
    equalRankFirstRowTest F d ν j (fun i => x i.rev) = equalRankNormalizedLastRowTest F ν d j x :=
  equalRankFirstRowTest_reverse F d ν j x

private theorem standardCharacter_eq_one_of_principal
    (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : (T).additiveConductor ψ = 0)
    (d j : ℕ) (u : U[d + 1]) (hu : u.val ∈ K[d, j]) : standardCharacter ψ d u = 1 := by
  have h := (UnequalRankMirabolicUnitTest.mem_principalLevelSubgroup_iff u.val).mp hu
  have htriv := ((T).additiveTrivialAt_iff_le_conductor ψ (-(j : ℤ))).mpr (by rw [hψ]; omega)
  apply Units.ext
  rw [standardCharacter_eq_product]
  change (∏ i : Fin d, ψ.complex (u.val.val i.castSucc i.succ)) = 1
  apply Finset.prod_eq_one
  intro i _
  have hi := h.1 i.castSucc i.succ
  have hne : i.castSucc ≠ i.succ := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
  rw [Matrix.one_apply, ite_eq_right hne, sub_zero, RankOneBox.levelSet_eq_additiveLattice F j] at hi
  exact congrArg (fun z : Circle => (z : ℂ)) (htriv _ hi)

private theorem rankInclusion_mem_principal {n j : ℕ} (hj : 0 < j) (g : G[n + 1])
    (hg : g ∈ K[n, j]) : rankInclusion 1 g ∈ K[n + 1, j] := by
  have h := (UniformRankOneTwist.val_mem_principalSet_iff F hj g).mpr hg
  apply (UniformRankOneTwist.val_mem_principalSet_iff F hj _).mp
  intro i k
  change (Mirabolic.levi g).val i k -
    (1 : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) F.Carrier) i k ∈
      (T).additiveLattice (-(j : ℤ))
  induction i using Fin.lastCases with
  | last =>
    have he : (Mirabolic.levi g).val (Fin.last (n + 1)) k =
        (1 : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) F.Carrier) (Fin.last (n + 1)) k := by
      rw [Mirabolic.levi_bottom, Matrix.one_apply]
      simp only [eq_comm]
    rw [he, sub_self]
    exact ((T).additiveLattice _).zero_mem
  | cast i =>
    induction k using Fin.lastCases with
    | last =>
      rw [Mirabolic.levi_last, Matrix.one_apply, ite_eq_right (Fin.castSucc_ne_last i), sub_zero]
      exact ((T).additiveLattice _).zero_mem
    | cast k =>
      rw [Mirabolic.levi_first]
      simpa only [Matrix.sub_apply, Matrix.one_apply, Fin.castSucc_inj] using h i k

private theorem not_mem_principalOrbit {d j : ℕ} {g : G[d + 1]}
    (hg : (Quotient.mk _ g : Q[d + 1]) ∉ O[d, j]) :
    ¬ ∃ u : U[d + 1], ∃ k ∈ K[d, j], g = u.val * k := by
  rintro ⟨u, k, hk, rfl⟩
  apply hg
  exact ⟨k, hk, leftQuotientMap_subgroup_mul _ u k |>.symm⟩

private theorem not_mem_principalOrbit_rankInclusion {n j : ℕ} (hj : 0 < j) {g : G[n + 1]}
    (hg : (Quotient.mk _ g : Q[n + 1]) ∉ O[n, j]) :
    ¬ ∃ u : U[n + 1 + 1], ∃ k ∈ K[n + 1, j], rankInclusion 1 g = u.val * k := by
  rintro ⟨u, k, hk, he⟩
  let a : mirabolic (n + 1) F.Carrier := ⟨u.val, upperUnipotent_le_mirabolic u.property⟩
  have hkP : k ∈ mirabolic (n + 1) F.Carrier := by
    have hk' : u.val⁻¹ * rankInclusion 1 g = k := by rw [he, inv_mul_cancel_left]
    exact hk' ▸ mul_mem (inv_mem a.property) (Mirabolic.levi g).property
  let b : mirabolic (n + 1) F.Carrier := ⟨k, hkP⟩
  have hlev : Mirabolic.levi g = a * b := Subtype.ext he
  have hpr : g = Mirabolic.projection a * Mirabolic.projection b := by
    rw [← map_mul, ← hlev, Mirabolic.projection_levi]
  have ha := MirabolicQuotient.projection_mem_upperUnipotent (u := a) u.property
  have hb : Mirabolic.projection b ∈ levelOpen (K[n + 1, j]) := ⟨b, hk, rfl⟩
  rw [levelOpen_principalLevel F n hj] at hb
  exact not_mem_principalOrbit F hg ⟨⟨Mirabolic.projection a, ha⟩, Mirabolic.projection b, hb, hpr⟩

/-- The inverse-character restriction to the upper-left block. -/
def inverseWhittakerCorankRestriction {n : ℕ} (ψ : UnitaryAdditiveCharacter F.Carrier)
    (W' : InverseWhittakerFunctions ψ (n + 1)) : InverseWhittakerFunctions ψ n where
  val g := W'.val (rankInclusion 1 g)
  property u g := by
    change W'.val (rankInclusion 1 (u.val * g)) = _
    rw [map_mul]
    change W'.val ((corankOneUnipotent u).val * rankInclusion 1 g) = _
    rw [W'.property]
    change (((standardCharacter ψ (n + 1) (corankOneUnipotent u))⁻¹ : ℂˣ) : ℂ) * _ =
      (((standardCharacter ψ n u)⁻¹ : ℂˣ) : ℂ) * _
    rw [corankOne_standardCharacter]

private theorem principalNorm (d j : ℕ) {g : G[d + 1]} (hg : g ∈ K[d, j]) :
    (T).normalizedAbsHom g.val.det = 1 := by
  have h := NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup g
    (equalRankPrincipalLevel_le_integral F d j hg)
  exact congrArg Units.val h

private theorem principalWeight (d j : ℕ) {g : G[d + 1]} (hg : g ∈ K[d, j]) (s : ℂ) :
    determinantWeight abv g s = 1 := by
  have hh : abv g.val.det = 1 := by
    change ((T).normalizedAbsHom g.val.det : ℝ) = 1
    rw [principalNorm F d j hg]
    rfl
  simp [determinantWeight, hh]

set_option maxHeartbeats 5500000 in
/-- Principal-orbit tests determine the scalar in the last-row reduction
by their quotient masses. -/
private theorem exists_principalOrbitTests (n : ℕ) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hψ : (T).additiveConductor ψ = 0) {j : ℕ} (hj : 0 < j)
    (μ : Measure Q[n + 1 + 1]) (μ' : Measure Q[n + 1]) :
    ∃ (W : WhittakerFunctions ψ (n + 1)) (W' : InverseWhittakerFunctions ψ (n + 1)),
      (∀ (g : G[n + 1 + 1]) (k : K[n + 1, j]), W.val (g * k.val) = W.val g) ∧
      (∀ (g : G[n + 1 + 1]) (k : K[n + 1, j]), W'.val (g * k.val) = W'.val g) ∧
      (∀ s : ℂ, equalRankIntegral ψ abv μ W W' (equalRankLastRowIndicator F (n + 1) j) s =
        (μ.real (O[n + 1, j]) : ℂ)) ∧
      (∀ s : ℂ, corankOneIntegral ψ abv μ' W (inverseWhittakerCorankRestriction F ψ W') s =
        (μ'.real (O[n, j]) : ℂ)) := by
  let N := U[n + 1 + 1]
  let J := K[n + 1, j]
  let χ := standardCharacter ψ (n + 1)
  let χ' := inverseStandardCharacter ψ (n + 1)
  have hχ (u : N) (hu : u.val ∈ J) : χ u = 1 :=
    standardCharacter_eq_one_of_principal F ψ hψ (n + 1) j u hu
  have hχ' (u : N) (hu : u.val ∈ J) : χ' u = 1 := by
    change (χ u)⁻¹ = 1
    rw [hχ u hu, inv_one]
  let W : WhittakerFunctions ψ (n + 1) :=
    ⟨cosetExtension N J.toSubgroup χ, cosetExtension_left hχ⟩
  let W' : InverseWhittakerFunctions ψ (n + 1) :=
    ⟨cosetExtension N J.toSubgroup χ', cosetExtension_left hχ'⟩
  have hv (k : G[n + 1 + 1]) (hk : k ∈ J) : W.val k = 1 ∧ W'.val k = 1 := by
    constructor
    · simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using
        cosetExtension_mul hχ 1 hk
    · simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using
        cosetExtension_mul hχ' 1 hk
  have hz (g : G[n + 1 + 1]) (hg : ¬ ∃ u : N, ∃ k ∈ J, g = u.val * k) :
      W.val g = 0 := cosetExtension_eq_zero hg
  have hO (d : ℕ) : IsOpen (O[d, j]) := isOpen_compactOpenQuotientOrbit _ _
  refine ⟨W, W', fun g k => cosetExtension_right hχ g k.property,
    fun g k => cosetExtension_right hχ' g k.property, ?_, ?_⟩
  · intro s
    have he : equalRankIntegrand ψ abv W W' (equalRankLastRowIndicator F (n + 1) j) s =
        (O[n + 1, j]).indicator (fun _ => (1 : ℂ)) := by
      funext q
      by_cases hq : q ∈ O[n + 1, j]
      · rw [Set.indicator_of_mem hq]
        obtain ⟨k, hk, rfl⟩ := hq
        change equalRankIntegrand ψ abv W W' (equalRankLastRowIndicator F (n + 1) j) s
          (Quotient.mk _ k) = _
        have hrow : lastRow k ∈ lastRow '' (J : Set G[n + 1 + 1]) := ⟨k, hk, rfl⟩
        rw [equalRankIntegrand_mk, (hv k hk).1, (hv k hk).2, principalWeight F _ _ hk,
          equalRankLastRowIndicator_apply, equalRankLastRowBox_eq_image F _ hj,
          Set.indicator_of_mem hrow]
        simp
      · rw [Set.indicator_of_notMem hq]
        obtain ⟨g, rfl⟩ := Quotient.exists_rep q
        rw [equalRankIntegrand_mk, hz g (not_mem_principalOrbit F hq)]
        simp
    rw [equalRankIntegral, he, integral_indicator (hO _).measurableSet,
      integral_const, measureReal_def, Measure.restrict_apply_univ, Complex.real_smul, mul_one]
    rfl
  · intro s
    have he : corankOneIntegrand ψ abv W (inverseWhittakerCorankRestriction F ψ W') s =
        (O[n, j]).indicator (fun _ => (1 : ℂ)) := by
      funext q
      by_cases hq : q ∈ O[n, j]
      · rw [Set.indicator_of_mem hq]
        obtain ⟨k, hk, rfl⟩ := hq
        change corankOneIntegrand ψ abv W (inverseWhittakerCorankRestriction F ψ W') s
          (Quotient.mk _ k) = _
        rw [corankOneIntegrand_mk, principalWeight F _ _ hk]
        change W.val (rankInclusion 1 k) * W'.val (rankInclusion 1 k) * 1 = _
        have hk' := rankInclusion_mem_principal F hj k hk
        rw [(hv _ hk').1, (hv _ hk').2, mul_one, mul_one]
      · rw [Set.indicator_of_notMem hq]
        obtain ⟨g, rfl⟩ := Quotient.exists_rep q
        rw [corankOneIntegrand_mk, hz (rankInclusion 1 g) (not_mem_principalOrbit_rankInclusion F hj hq)]
        simp
    rw [corankOneIntegral, he, integral_indicator (hO _).measurableSet,
      integral_const, measureReal_def, Measure.restrict_apply_univ, Complex.real_smul, mul_one]
    rfl

variable (ν : AdditiveHaarMeasure F.Carrier) (n : ℕ)
local notation "η[" d "]" =>
  equalRankExchangeHaar F d (rectangularMeasure ν (d + 1) (d + 1))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3000 in
set_option linter.overlappingInstances false in
/-- The principal last-row reduction after division by the row box mass.
Its scalar is independent of both the level and the Whittaker functions. -/
theorem equalRankNormalizedLastRowReduction
    (ψ₀ : UnitaryAdditiveCharacter F.Carrier) (hψ₀ : (T).additiveConductor ψ₀ = 0)
    (dn : Measure U[n + 1 + 1]) [dn.IsHaarMeasure] [dn.Regular] [dn.IsMulRightInvariant]
    (dn' : Measure U[n + 1]) [dn'.IsHaarMeasure] [dn'.Regular] [dn'.IsMulRightInvariant]
    (μ : Measure Q[n + 1 + 1]) (μ' : Measure Q[n + 1])
    (hμ : IsCompatible U[n + 1 + 1] η[n + 1] dn μ)
    (hμ' : IsCompatible U[n + 1] η[n] dn' μ')
    (κ : ℝ) (hκ : HasUniformPrincipalOrbitMass F ν n μ μ' κ)
    {j : ℕ} (hj : 0 < j) (ψ : UnitaryAdditiveCharacter F.Carrier)
    (W : WhittakerFunctions ψ (n + 1)) (W' : InverseWhittakerFunctions ψ (n + 1))
    (hW : ∀ (g : G[n + 1 + 1]) (k : K[n + 1, j]), W.val (g * k.val) = W.val g)
    (hW' : ∀ (g : G[n + 1 + 1]) (k : K[n + 1, j]), W'.val (g * k.val) = W'.val g)
    (s : ℂ) :
    (EqualRankConverges ψ abv μ W W' (equalRankNormalizedLastRowTest F ν (n + 1) j) s ↔
      CorankOneConverges ψ abv μ' W (inverseWhittakerCorankRestriction F ψ W') (s - 1 / 2)) ∧
    equalRankIntegral ψ abv μ W W' (equalRankNormalizedLastRowTest F ν (n + 1) j) s =
      (κ : ℂ) * corankOneIntegral ψ abv μ' W
        (inverseWhittakerCorankRestriction F ψ W') (s - 1 / 2) := by
  let J := K[n + 1, j]
  let Φ := equalRankLastRowIndicator F (n + 1) j
  let B : ℝ := equalRankPrincipalScalarMass F ν j ^ (n + 1 + 1)
  let vol : Measure (Fin (n + 1) → F.Carrier) := Measure.addHaar
  have hscalar (a : F.Carrier) (ha : a ≠ 0) :
      (Measure.addHaar : Measure F.Carrier).map (fun x => a * x) =
        ((T).normalizedAbsHom a)⁻¹ • Measure.addHaar :=
    padicScalarHaarScaling F T Measure.addHaar (Units.mk0 a ha)
  have hdet (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier) (hM : M.det ≠ 0) :
      vol.map (Matrix.toLin' M) = ((T).normalizedAbsHom M.det)⁻¹ • vol :=
    haarMeasure_map_matrix Measure.addHaar (T).normalizedAbsHom hscalar vol hM
  let : (η[n + 1]).IsHaarMeasure := equalRankExchangeHaar_isHaarMeasure F ν (n + 1)
  let : (η[n]).IsHaarMeasure := equalRankExchangeHaar_isHaarMeasure F ν n
  let : (η[n + 1]).Regular := equalRankExchangeHaar_regular F ν (n + 1)
  let : (η[n]).Regular := equalRankExchangeHaar_regular F ν n
  have hJ : IsCompact (J : Set G[n + 1 + 1]) :=
    Conductor.isCompact_principalLevelOpenSubgroup F.Carrier (n + 1) j
  obtain ⟨c, _, hred⟩ := lastRowReduction (T).normalizedAbsHom abv (fun _ => rfl) vol hdet
    η[n + 1] dn η[n] dn' μ μ' hμ hμ' J hJ (fun k hk => principalNorm F _ _ hk)
  have hΦ := equalRankLastRowIndicator_eq_image F (n + 1) hj
  obtain ⟨W₀, W₀', h₀, h₀', hI, hI'⟩ := exists_principalOrbitTests F n ψ₀ hψ₀ hj μ μ'
  have hid := (hred ψ₀ W₀ W₀' (inverseWhittakerCorankRestriction F ψ₀ W₀') Φ
    h₀ h₀' (fun _ => rfl) hΦ 0).2
  change equalRankIntegral ψ₀ abv μ W₀ W₀' (equalRankLastRowIndicator F (n + 1) j) 0 =
    (c : ℂ) * corankOneIntegral ψ₀ abv μ' W₀
      (inverseWhittakerCorankRestriction F ψ₀ W₀') (0 - 1 / 2) at hid
  rw [hI, hI'] at hid
  have hid' : μ.real (O[n + 1, j]) = c * μ'.real (O[n, j]) := by exact_mod_cast hid
  have hm := hμ'.compactOpenQuotientOrbit_mass (K[n, j])
    (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n j)
  have hm' : 0 < μ'.real (O[n, j]) := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have hc : c = κ * B := mul_right_cancel₀ hm'.ne' (hid'.symm.trans (hκ.2 j hj))
  have hB : (B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos (equalRankPrincipalScalarMass_pos F ν j) _).ne'
  have htarget := hred ψ W W' (inverseWhittakerCorankRestriction F ψ W') Φ
    hW hW' (fun _ => rfl) hΦ s
  have he : equalRankIntegrand ψ abv W W' (equalRankNormalizedLastRowTest F ν (n + 1) j) s =
      fun q => (B : ℂ)⁻¹ * equalRankIntegrand ψ abv W W' Φ s q := by
    funext q
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    simp only [equalRankIntegrand_mk]
    change W.val g * W'.val g * ((B : ℂ)⁻¹ * Φ (lastRow g)) * _ =
      (B : ℂ)⁻¹ * (W.val g * W'.val g * Φ (lastRow g) * _)
    ring
  constructor
  · rw [EqualRankConverges, he, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hB))]
    exact htarget.1
  · rw [equalRankIntegral, he, integral_const_mul]
    change (B : ℂ)⁻¹ * equalRankIntegral ψ abv μ W W' Φ s = _
    rw [htarget.2, hc]
    push_cast
    field_simp

end Langlands.Shahidi
