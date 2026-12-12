import Langlands.Representation.Shahidi.EqualRankDualRow

/-! # Evaluation of the dual equal-rank integral on a principal Kirillov test -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory QuotientIntegration RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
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

local notation "r" => n + 1
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "G₊" => GeneralLinear (n + 1 + 1) F.Carrier
local notation "U" => upperUnipotent (n + 1) F.Carrier
local notation "U₊" => upperUnipotent (n + 1 + 1) F.Carrier
local notation "Q" => LeftQuotient (GeneralLinear.upperUnipotent (n + 1) F.Carrier)
local notation "Q₊" => LeftQuotient (GeneralLinear.upperUnipotent (n + 1 + 1) F.Carrier)
local notation "K" => Conductor.principalLevelOpenSubgroup F.Carrier n
local notation "K₊" => Conductor.principalLevelOpenSubgroup F.Carrier (n + 1)
local notation "O" => equalRankKirillovOrbit F n
local notation "θ" => quotientReflection (n + 1) F.Carrier
local notation "abv" => normalizedAbsoluteValue T

/-- Values of a lower-right Whittaker coefficient on the principal
subgroup and its support over the principal quotient orbit. -/
def HasPrincipalKirillovValues (j : ℕ) (c : ℂ) (f : G → ℂ) : Prop :=
  (∀ k ∈ K j, f k = c) ∧ (∀ g : G, (Quotient.mk _ g : Q) ∉ O j → f g = 0)

theorem HasPrincipalKirillovValues.mul (j : ℕ) {c : ℂ} {f : G → ℂ}
    (hf : HasPrincipalKirillovValues F n j c f) (a : ℂ) :
    HasPrincipalKirillovValues F n j (a * c) (fun g => a * f g) :=
  ⟨fun k hk => congrArg (a * ·) (hf.1 k hk),
    fun g hg => by
      change a * f g = 0
      rw [hf.2 g hg, mul_zero]⟩

theorem equalRankKirillovPairing_of_principalValues
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G₊ V)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ : glFunctionals ψ r π)
    (ν : Measure Q) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν]
    (b : InvariantPositiveForm π) (hb : IsKirillovPairingNormalized ψ r π ℓ b ν)
    (j : ℕ) (v w : V) (hv : ∀ k ∈ K j, π (kirillovInclusion r k) v = v)
    (hw : HasPrincipalKirillovValues F n j ((ν.real (O j))⁻¹ : ℝ)
      (fun g => ℓ.val (π (kirillovInclusion r g) w))) :
    b.inner w v = ℓ.val v := by
  apply equalRankKirillovTest_pairing F n π ψ ℓ ν b hb j v w
  funext x
  by_cases hx : x ∈ O j
  · rw [Set.indicator_of_mem hx]
    obtain ⟨k, hk, rfl⟩ := hx
    change kirillovPairingIntegrand ψ r π ℓ v w (Quotient.mk _ k) = _
    have hkw : ℓ.val (π (kirillovInclusion r k) w) = ((ν.real (O j))⁻¹ : ℝ) := hw.1 k hk
    rw [kirillovPairingIntegrand_mk, hv k hk, hkw, Complex.conj_ofReal]
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    have hgw : ℓ.val (π (kirillovInclusion r g) w) = 0 := hw.2 g hx
    rw [kirillovPairingIntegrand_mk, hgw, map_zero, mul_zero]

private theorem reflected_notMem_orbit {j : ℕ} {g : G}
    (hg : (Quotient.mk _ g : Q) ∉ O j) : (Quotient.mk _ (θ g) : Q) ∉ O j := by
  rintro ⟨k, hk, he⟩
  apply hg
  refine ⟨θ k, quotientReflection_mem_principalLevel F n k hk, ?_⟩
  have hr := congrArg (quotientReflectionHomeomorph r F.Carrier) he
  change (Quotient.mk _ (θ k) : Q) = Quotient.mk _ (θ (θ g)) at hr
  simpa only [leftQuotientMap_apply, quotientReflection_involutive] using hr

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (W : WhittakerFunctions ψ (n + 1)) (W' : InverseWhittakerFunctions ψ (n + 1))

local notation "D₁" => equalRankTranslatedDual F (n + 1) ψ W
local notation "D₂" => inverseWhittakerCorankRestriction F (ψ.scale (-1))
  (equalRankInverseTranslatedDual F (n + 1) ψ W')
local notation "testValue₁" => fun g => W.val ((-1 : G₊) * kirillovInclusion r g)
local notation "testValue₂" => fun g => W'.val ((-1 : G₊) * kirillovInclusion r g)

set_option maxHeartbeats 3200000 in
/-- The reflected corank-one product is a constant on the principal
orbit. Its determinant weight is one there for every spectral parameter. -/
theorem equalRankDualCorankIntegrand_of_principalValues (l : ℕ) (c₁ c₂ : ℂ)
    (hW : ∀ k ∈ K l, testValue₁ k = c₁)
    (hW' : HasPrincipalKirillovValues F n l c₂ testValue₂) (s : ℂ) :
    corankOneIntegrand (ψ.scale (-1)) abv D₁ D₂ s =
      (O l).indicator (fun _ => c₁ * c₂) := by
  have he (g : G) : corankOneIntegrand (ψ.scale (-1)) abv D₁ D₂ s (Quotient.mk _ g) =
      testValue₁ (θ g) * testValue₂ (θ g) * determinantWeight abv g (s - 1 / 2) := by
    rw [corankOneIntegrand_mk]
    change (D₁).val (rankInclusion 1 g) *
      (equalRankInverseTranslatedDual F (n + 1) ψ W').val (rankInclusion 1 g) *
      determinantWeight abv g (s - 1 / 2) = _
    rw [equalRankTranslatedDual_apply, equalRankInverseTranslatedDual_apply,
      quotientReflection_rankInclusion F n]
  funext q
  by_cases hq : q ∈ O l
  · rw [Set.indicator_of_mem hq]
    obtain ⟨k, hk, rfl⟩ := hq
    change corankOneIntegrand (ψ.scale (-1)) abv D₁ D₂ s (Quotient.mk _ k) = _
    have hθ := quotientReflection_mem_principalLevel F n k hk
    have hnorm := NormalizedIntertwining.determinantNorm_eq_one_of_mem_integralSubgroup k
      (equalRankPrincipalLevel_le_integral F n l hk)
    have habv : abv k.val.det = 1 := congrArg (fun z : NNRealˣ => (z.val : ℝ)) hnorm
    rw [he, hW _ hθ, hW'.1 _ hθ, determinantWeight, habv, Complex.ofReal_one,
      Complex.one_cpow, mul_one]
  · rw [Set.indicator_of_notMem hq]
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [he, hW'.2 _ (reflected_notMem_orbit F n hq), mul_zero, zero_mul]

variable (ν : AdditiveHaarMeasure F.Carrier)

local notation "η[" d "]" =>
  equalRankExchangeHaar F d (rectangularMeasure ν (d + 1) (d + 1))

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 3000 in
set_option linter.overlappingInstances false in
/-- A principal Kirillov test makes the dual Fourier integral absolutely
convergent and constant in the spectral parameter. The row level and the
level of the Kirillov test may be chosen separately. -/
theorem equalRankDualIntegral_of_principalValues (hψ : (T).additiveConductor ψ = 0)
    (hν : IsRowSelfDual ψ ν (r + 1))
    (dn : Measure U₊) [dn.IsHaarMeasure] [dn.Regular] [dn.IsMulRightInvariant]
    (dn' : Measure U) [dn'.IsHaarMeasure] [dn'.Regular] [dn'.IsMulRightInvariant]
    (μ : Measure Q₊) (μ' : Measure Q)
    (hμ : IsCompatible U₊ η[n + 1] dn μ) (hμ' : IsCompatible U η[n] dn' μ')
    (κ : ℝ) (hκ : HasUniformPrincipalOrbitMass F ν n μ μ' κ)
    {j : ℕ} (hj : 0 < j)
    (hJ : ∀ (g : G₊) (k : K₊ j), W.val (g * k.val) = W.val g)
    (hJ' : ∀ (g : G₊) (k : K₊ j), W'.val (g * k.val) = W'.val g)
    (l : ℕ) (c₁ c₂ : ℂ) (hW : ∀ k ∈ K l, testValue₁ k = c₁)
    (hW' : HasPrincipalKirillovValues F n l c₂ testValue₂)
    (Φ : SchwartzBruhat (Fin (r + 1) → F.Carrier))
    (hΦ : IsRowFourierPair ψ ν (equalRankRowPhaseCutoff F (n + 1) ψ j) Φ) (s : ℂ) :
    EqualRankConverges (ψ.scale (-1)) abv μ (firstDualFunction ψ (n + 1) W)
      (secondDualFunction ψ (n + 1) W') Φ s ∧
    equalRankIntegral (ψ.scale (-1)) abv μ (firstDualFunction ψ (n + 1) W)
      (secondDualFunction ψ (n + 1) W') Φ s = (κ : ℂ) * ((μ'.real (O l) : ℂ) * (c₁ * c₂)) := by
  have hchange := equalRankDualRow_translate F (n + 1) ψ ν μ hμ.right_invariant W W' j Φ
    (equalRankRowPhaseCutoff_fourier F (n + 1) ψ ν hν j hΦ) s
  have hred := equalRankNormalizedLastRowReduction F ν n ψ hψ dn dn' μ μ' hμ hμ' κ hκ hj
    (ψ.scale (-1)) D₁ (equalRankInverseTranslatedDual F (n + 1) ψ W')
    (equalRankTranslatedDual_fixed F (n + 1) ψ W hJ)
    (equalRankInverseTranslatedDual_fixed F (n + 1) ψ W' hJ') s
  have he := equalRankDualCorankIntegrand_of_principalValues F n ψ W W' l c₁ c₂ hW hW' (s - 1 / 2)
  have hm := hμ'.compactOpenQuotientOrbit_mass (K l)
    (Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n l)
  have ho : MeasurableSet (O l) := (isOpen_compactOpenQuotientOrbit U (K l)).measurableSet
  have hi : CorankOneConverges (ψ.scale (-1)) abv μ' D₁ D₂ (s - 1 / 2) := by
    rw [CorankOneConverges, he]
    exact (integrableOn_const hm.2.ne).integrable_indicator ho
  refine ⟨hchange.1.mpr (hred.1.mpr hi), ?_⟩
  rw [hchange.2, hred.2, corankOneIntegral, he, integral_indicator ho, integral_const,
    measureReal_def, Measure.restrict_apply_univ, Complex.real_smul]
  rfl

end Langlands.Shahidi
