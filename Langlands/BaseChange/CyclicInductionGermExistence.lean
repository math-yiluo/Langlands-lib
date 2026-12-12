import Langlands.BaseChange.CyclicInductionGermParameters
import Langlands.BaseChange.CyclicInductionPrincipalGermStep
import Langlands.BaseChange.CyclicOrdinaryCompactGermTransport
import Langlands.BaseChange.HoweFactorizationRecurrenceCoordinates

/-! # Simultaneous compact germ expansions in a multiplication chart -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands LocalClassField MeasureTheory QuotientIntegration Unramified
  ValuativeRel

universe u v w

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  (K : PadicField.{w} p)

local notation "L" => F.Carrier
local notation "M" => E.Carrier
local notation "A" => K.Carrier
local notation "TF" => F.canonicalTopologicalData
local notation "TE" => E.canonicalTopologicalData
local notation "TK" => K.canonicalTopologicalData

/-- Additive Haar measure normalized on the integer ring. -/
theorem exists_cyclicGermAddHaar [MeasurableSpace L] [BorelSpace L] :
    ∃ μ : Measure L, μ.IsAddHaarMeasure ∧ μ.real (𝒪[L] : Set L) = 1 := by
  let T := F.canonicalTopologicalData
  let : T2Space F.Carrier := T.fieldT2
  let S : TopologicalSpace.PositiveCompacts F.Carrier :=
    { carrier := 𝒪[F.Carrier]
      isCompact' := T.isCompact_integers
      interior_nonempty' := by
        rw [(Valuation.isOpen_integer (v := valuation F.Carrier)).interior_eq]
        exact ⟨0, Subring.zero_mem _⟩ }
  let μF := Measure.addHaarMeasure S
  have hμF : μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1 := by
    change (μF (S : Set F.Carrier)).toReal = 1
    rw [Measure.addHaarMeasure_self, ENNReal.toReal_one]
  exact ⟨μF, inferInstance, hμF⟩

/-- A scaling unit of the order required by a given slope numerator. -/
theorem exists_cyclicGermScalingUnit (d : ℤ) : ∃ c : Lˣ, (TF).ord (c : L) = -d := by
  obtain ⟨c, hc, ho⟩ := (TF).ord_surjective_nonzero (-d)
  exact ⟨Units.mk0 c hc, ho⟩

section Orders

variable [Algebra E.Carrier K.Carrier] [IsScalarTower (Padic p) E.Carrier K.Carrier]
  [FiniteDimensional E.Carrier K.Carrier]

/-- Multiplication by a unit of the integer ring has determinant of valuation one. -/
theorem valuation_det_multiplicationMatrix_of_unit {m : ℕ}
    (B : Module.Basis (Fin m) M A) (z : Aˣ) (hz : valuation A (z : A) = 1) :
    valuation M (multiplicationMatrix B z).val.det = 1 := by
  apply (ord_eq_zero_iff_valuation_eq_one (determinant (multiplicationMatrix B z))).mp
  have h := residueDegree_mul_ord_relative_norm E K TE TK (z : A)
  have ho : (TK).ord (z : A) = 0 := (ord_eq_zero_iff_valuation_eq_one z).mpr hz
  rw [← determinant_multiplicationMatrix B z, ho, mul_zero] at h
  apply mul_left_cancel₀ (show ((TE).residueDegree : ℤ) ≠ 0 by exact_mod_cast (TE).residueDegree_pos.ne')
  rw [mul_zero]
  exact h

/-- A nonzero element of the maximal ideal gives a positive reduced slope. -/
theorem exists_cyclicGermParameters_of_valuation_lt_one {m : ℕ}
    (B : Module.Basis (Fin m) M A) (x : Aˣ) (hx : valuation A (x : A) < 1) :
    ∃ e s k : ℕ, 0 < e ∧ 0 < s ∧ 0 < k ∧ e * s = m ∧ Int.gcd (e : ℤ) (k : ℤ) = 1 ∧
      (TE).ord (determinant (multiplicationMatrix B x) : M) = (k : ℤ) * (s : ℤ) := by
  have ho : 0 < (TK).ord (x : A) := by
    have hd : (TK).discreteValuation (x : A) < 1 := by
      change (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt A) (valuation A (x : A)) < 1
      simpa only [map_one] using (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt A).strictMono hx
    apply neg_pos.mpr
    exact (WithZero.log_lt_iff_lt_exp (((TK).discreteValuation.ne_zero_iff).mpr x.ne_zero)).mpr
      (by simpa only [WithZero.exp_zero] using hd)
  let a := (TE).ord (determinant (multiplicationMatrix B x) : M)
  have ha : 0 < a := by
    have h := residueDegree_mul_ord_relative_norm E K TE TK (x : A)
    rw [← determinant_multiplicationMatrix B x] at h
    have hpos : 0 < ((TK).residueDegree : ℤ) := by exact_mod_cast (TK).residueDegree_pos
    have hE : 0 < ((TE).residueDegree : ℤ) := by exact_mod_cast (TE).residueDegree_pos
    exact pos_of_mul_pos_right (h.symm ▸ mul_pos hpos ho : 0 < ((TE).residueDegree : ℤ) * a) hE.le
  have hm : 0 < m := by
    have hdim : Module.finrank M A = m := by simpa using Module.finrank_eq_card_basis B
    exact hdim ▸ (Module.finrank_pos : 0 < Module.finrank M A)
  let s := m.gcd a.toNat
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ hm
  have he : m / s * s = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hk : a.toNat / s * s = a.toNat := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨m / s, s, a.toNat / s, Nat.pos_of_mul_pos_right (show 0 < m / s * s by rw [he]; exact hm), hs,
    Nat.pos_of_mul_pos_right (show 0 < a.toNat / s * s by rw [hk]; exact Int.pos_iff_toNat_pos.mp ha),
    he, ?_, ?_⟩
  · simpa only [Int.gcd_def, Int.natAbs_natCast] using
      (Nat.coprime_div_gcd_div_gcd hs : Nat.Coprime (m / s) (a.toNat / s)).gcd_eq_one
  · rw [← Nat.cast_mul, hk, Int.toNat_of_nonneg ha.le]

end Orders

/-- The prescribed determinant order gives simultaneous compact germ expansions
for the multiplication matrix and its restriction of scalars. -/
def CyclicInductionGermExistenceStatement : Prop :=
  ∀ [Algebra L M] [IsScalarTower (Padic p) L M] [FiniteDimensional L M] [IsGalois L M]
    [Algebra L A] [IsScalarTower (Padic p) L A] [FiniteDimensional L A]
    [Algebra M A] [IsScalarTower (Padic p) M A] [FiniteDimensional M A] [IsScalarTower L M A],
    (TF).ramificationIndex = (TE).ramificationIndex →
    ∀ (κ : Lˣ →* Circle), Continuous κ → κ.ker = normSubgroup L M →
    let r := Module.finrank L M
    ∀ {N m e s : ℕ} (_hm : 0 < m) (h : N = m * r) (he : 0 < e)
      (hF : e * (r * s) = N) (hE : e * (1 * s) = m)
      (B : Module.Basis (Fin r) L M) (B' : Module.Basis (Fin m) M A)
      (σ : Gal(M/L)), IsCyclicAlgebra σ r →
    ∀ (z : Aˣ),
    let γ' := multiplicationMatrix B' z
    let γ := restrictionEmbeddingAtRank B h γ'
    IsRegularSemisimple γ →
    ∀ (d : ℤ), Int.gcd (e : ℤ) d = 1 → (TE).ord (determinant γ' : M) = d * (s : ℤ) →
    ∀ {π : 𝒪[L]} (hπ : Irreducible π) {πE : 𝒪[M]} (hπE : Irreducible πE)
      (c : Lˣ) (cE : Mˣ), (TF).ord (c : L) = -d → (TE).ord (cE : M) = -d →
    ∀ (μF : Measure (GeneralLinear N L)) [μF.IsHaarMeasure]
      (μE : Measure (GeneralLinear m M)) [μE.IsHaarMeasure],
    μF (standardMaximalCompact L N) = 1 → μE (standardMaximalCompact M m) = 1 →
    ∀ (μTF : Measure (glCentralizer γ)) [μTF.IsHaarMeasure] [μTF.IsMulRightInvariant]
      (μTE : Measure (glCentralizer γ')) [μTE.IsHaarMeasure] [μTE.IsMulRightInvariant]
      (νF : Measure (LeftQuotient (glCentralizer γ))) (νE : Measure (LeftQuotient (glCentralizer γ'))),
    IsCompatible (glCentralizer γ) μF μTF νF → IsCompatible (glCentralizer γ') μE μTE νE →
    ∃ gF gE : s.Partition → ℂ,
      IsCyclicCompactGermExpansion.{u,v} F hF Module.finrank_pos he hπ κ μF γ νF d c gF ∧
      IsCyclicCompactGermExpansion.{v,v} E hE Nat.one_pos he hπE 1 μE γ' νE d cE gE

set_option maxHeartbeats 1500000 in
theorem cyclicInductionGermExistence : CyclicInductionGermExistenceStatement.{u,v,w} F E K := by
  intro _ _ _ _ _ _ _ _ _ _ _ hu κ hκ hker r N m e s hm h he hF hE B B' σ hσ z γ' γ hreg
    d hcop ha π hπ πE hπE c cE hc hcE μF _ μE _ hμF hμE μTF _ _ μTE _ _ νF νE hνF hνE
  have hreg' := isRegularSemisimple_of_restrictionEmbedding hσ B
    ((isRegularSemisimple_restrictionEmbeddingAtRank B h γ').mp hreg)
  have hsE : γ' ∈ compactSlopeSet m cE e :=
    multiplicationMatrix_compactSlope_of_detOrder E K (by simpa only [one_mul] using hE : e * s = m)
      B' z d cE hcE ha
  have haF : (TF).ord (determinant γ : L) = d * ((r * s : ℕ) : ℤ) := by
    change (TF).ord (determinant (restrictionEmbeddingAtRank B h γ') : L) = _
    rw [ord_determinant_restrictionEmbeddingAtRank F E B h hu, ha, Nat.cast_mul]
    ring
  have hsF : γ ∈ compactSlopeSet N c e := by
    have heq : γ = multiplicationMatrix ((restrictionTowerBasis B B').reindex (finCongr h).symm) z :=
      restrictionEmbeddingAtRank_eq_multiplicationMatrix h B B' z
    rw [heq] at haF ⊢
    exact multiplicationMatrix_compactSlope_of_detOrder F K hF _ z d c hc haF
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hHaar, hμ⟩ := exists_cyclicGermAddHaar F
  have hn : 0 < N := by rw [h]; exact Nat.mul_pos hm hσ.pos
  obtain ⟨gF, hgF⟩ := cyclicCompactGermAtRank F E hu κ hκ hker hn hF hπ μ hμ μF hμF d hcop
    c hc γ hreg hsF μTF νF hνF
  obtain ⟨gE, hgE⟩ := cyclicOrdinaryCompactGermAtRank E hm hE hπE μE hμE d hcop
    cE hcE γ' hreg' hsE μTE νE hνE
  exact ⟨gF, gE, hgF, hgE⟩

end Langlands.BaseChange
