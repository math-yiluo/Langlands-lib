import Langlands.Endoscopy.GenericIntertwining.CompactAdjunction
import Langlands.Endoscopy.GenericIntertwining.BlockModels
import Langlands.Endoscopy.GenericIntertwining.ParabolicTransport
import Langlands.Representation.NormalizedIntertwining.WeylCovariantExchange
import Langlands.Representation.Aubert.GeneralLinearModulusCompatibilityProof

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal ComplexConjugate

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels
open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized
open Aubert.General Plancherel

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
local notation "T₀" => F.canonicalTopologicalData
local instance exchangeTopology : TopologicalSpace F.Carrier := (T₀).topology
local instance exchangeValuative : ValuativeRel F.Carrier := (T₀).valuativeRel
local instance exchangeField : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
local instance exchangeRing : IsTopologicalRing F.Carrier := isTopologicalRing T₀
local instance exchangeT2 : T2Space F.Carrier := (T₀).fieldT2
local instance exchangeCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T₀).generalLinearLocallyCompactSpace n
local instance exchangeNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T₀).generalLinearNonarchimedean n

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The Weyl pullback presented with the matrix radical used for the
block inversion coordinates. -/
abbrev blockTarget : LeviParabolic (B.leviSubgroup F.Carrier) :=
  ⟨targetParabolic F B σ, targetRadical F B σ, targetDecomposition F B σ,
    isClosed_targetRadical F B σ⟩

theorem blockTarget_eq : blockTarget F B σ = (weyl F B σ).pullback := by
  unfold blockTarget
  congr 1
  exact targetRadical_eq F B σ

local notation "P₀" => Parabolic.toLevi (standard F B)
local notation "Q₀" => blockTarget F B σ
local notation "A₀" => permutedShape B σ
local notation "w₀" => weylRepresentative (F := F) B σ

theorem half_standard (m : B.leviSubgroup F.Carrier) :
    ((standard F B).half.toMonoidHom ⟨m, (P₀).split.levi_le m.2⟩ : ℂ) =
      ((NNReal.sqrt ((T₀).leviModulus B ((B.leviEquiv F.Carrier).symm m) : ℝ≥0) : ℝ) : ℂ) := by
  change (HaarModulus.closedHalfCharacter (B.unipotentSubgroup F.Carrier)
    (B.isClosed_unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
    B.generalSemidirectDecomposition.levi_le_normalizer m : ℂ) = _
  simp only [HaarModulus.closedHalfCharacter, Jacquet.complexCharacter_apply,
    Jacquet.positiveHalfCharacter_apply]
  rw [B.generalLeviModulus_eq ((T₀).leviModulus B)
    (Langlands.Parabolic.generalLinearModulusCompatibility F T₀ B)]
  rfl

theorem half_target (m : B.leviSubgroup F.Carrier) :
    ((Q₀).toParabolic.half.toMonoidHom ⟨m, (Q₀).split.levi_le m.2⟩ : ℂ) =
      ((NNReal.sqrt (NormalizedIntertwining.targetLeviModulus T₀ B σ m : ℝ≥0) : ℝ) : ℂ) := by
  have t : (Q₀).toParabolic.Transport (Continuous.innerConjugationEquiv w₀) (standard F A₀) := by
    rw [blockTarget_eq]
    exact ⟨(weyl F B σ).transports_pullback.parabolic, (weyl F B σ).carries,
      (weyl F B σ).transports_pullback.radical⟩
  let m' := permutedLeviEquiv (F := F) B σ ((B.leviEquiv F.Carrier).symm m)
  have h : t.parabolicEquiv ⟨m, (Q₀).split.levi_le m.2⟩ =
      ⟨(A₀).leviEquiv F.Carrier m', (standard F A₀).split.levi_le ((A₀).leviEquiv F.Carrier m').2⟩ := by
    apply Subtype.ext
    change w₀ * (m : GeneralLinear N F.Carrier) * w₀⁻¹ = (A₀).leviEmbedding F.Carrier m'
    have he := weylRepresentative_conj_leviEmbedding (F := F) B σ ((B.leviEquiv F.Carrier).symm m)
    rw [show B.leviEmbedding F.Carrier ((B.leviEquiv F.Carrier).symm m) = m.val from
      congrArg Subtype.val ((B.leviEquiv F.Carrier).apply_symm_apply m)] at he
    exact he
  rw [t.half, h, half_standard F A₀ ((A₀).leviEquiv F.Carrier m'), MulEquiv.symm_apply_apply]
  rfl

theorem half_product (m : B.leviSubgroup F.Carrier) :
    conj ((standard F B).half.toMonoidHom ⟨m, (P₀).split.levi_le m.2⟩ : ℂ) *
      ((Q₀).toParabolic.half.toMonoidHom ⟨m, (Q₀).split.levi_le m.2⟩ : ℂ) =
      ((weylPairingCoefficient T₀ B σ m : ℝ) : ℂ) := by
  rw [half_standard F B, half_target F B σ, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rfl

local notation "G₀" => GeneralLinear N F.Carrier
local notation "X₀" => (InversionCoordinates B σ → F.Carrier)
local notation "Y₀" => (InversionCoordinates A₀ σ⁻¹ → F.Carrier)
local notation "K₀" => maximalCompact T₀ N
local notation "D₁" => WeylQuotient (LeviParabolic.N P₀) (LeviParabolic.N Q₀) 1
local notation "D₂" => WeylQuotient (LeviParabolic.N Q₀) (LeviParabolic.N P₀) 1

def forwardPoint (x : X₀) : (Q₀).N :=
  ⟨forwardRadicalPoint B σ x, Subgroup.mem_map_of_mem _ (inversionRadical_mem σ x)⟩

def reversePoint (y : Y₀) : (P₀).N :=
  ⟨reverseRadicalPoint B σ y, reverseRadicalPoint_mem_source B σ y⟩

local instance exchangeSecondCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
local instance exchangeGroupSecondCountable : SecondCountableTopology G₀ := (T₀).generalLinearSecondCountableTopology N
local instance exchangeGroupMeasurable : MeasurableSpace G₀ := borel _
local instance exchangeGroupBorel : BorelSpace G₀ := ⟨rfl⟩
local instance exchangeFrontMeasurable : MeasurableSpace D₁ := borel _
local instance exchangeBackMeasurable : MeasurableSpace D₂ := borel _
local instance exchangeFrontBorel : BorelSpace D₁ := ⟨rfl⟩
local instance exchangeBackBorel : BorelSpace D₂ := ⟨rfl⟩

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μ : Measure F.Carrier)
local notation "ν₁" => Measure.pi fun _ : InversionCoordinates B σ => μ
local notation "ν₂" => Measure.pi fun _ : InversionCoordinates A₀ σ⁻¹ => μ

/-- Product entry measure, projected onto the forward left quotient. -/
def forwardQuotientMeasure : Measure D₁ := (ν₁).map fun x => Quotient.mk _ (forwardPoint F B σ x)

/-- Product entry measure for the reverse permutation in source coordinates. -/
def reverseQuotientMeasure : Measure D₂ := (ν₂).map fun x => Quotient.mk _ (reversePoint F B σ x)

def forwardSlice : LeviParabolic.MeasuredSlice P₀ Q₀ ν₁ (forwardQuotientMeasure F B σ μ) where
  point := forwardPoint F B σ
  measured := by
    have h : Measurable (forwardPoint F B σ) :=
      (measurable_forwardRadicalPoint (F := F) B σ).subtype_mk
    exact ⟨continuous_quotient_mk'.measurable.comp h, rfl⟩

def reverseSlice : LeviParabolic.MeasuredSlice Q₀ P₀ ν₂ (reverseQuotientMeasure F B σ μ) where
  point := reversePoint F B σ
  measured := by
    have h : Measurable (reversePoint F B σ) :=
      (measurable_reverseRadicalPoint (F := F) B σ).subtype_mk
    exact ⟨continuous_quotient_mk'.measurable.comp h, rfl⟩

local instance exchangeSubgroupMeasurable (S : Subgroup G₀) : MeasurableSpace S := borel _
local instance exchangeSubgroupBorel (S : Subgroup G₀) : BorelSpace S := ⟨rfl⟩
local notation "d₀" => radicalNormalizationScale T₀ B μ
local notation "ν₀" => d₀ • Measure.pi fun _ : CommonRadicalCoordinates B σ => μ

variable [μ.IsAddHaarMeasure]

/-- The matrix coordinates satisfy all the radical exchange conditions
with the same additive Haar measure on each individual entry. -/
def blockExchange : LeviParabolic.RadicalExchange K₀ P₀ Q₀ (normalizedLeviMeasure T₀ B)
    (sourceRadicalMeasure B σ μ d₀) (targetRadicalMeasure B σ μ d₀)
    ν₀ ν₁ ν₂ (forwardQuotientMeasure F B σ μ) (reverseQuotientMeasure F B σ μ) where
  splitP := (semidirect_compact_split_iff (P₀).split K₀).mp
    (levi_mul_radical_mem_maximalCompact_iff B T₀)
  splitQ := (semidirect_compact_split_iff (Q₀).split K₀).mp
    (levi_mul_targetRadical_mem_maximalCompact_iff B σ T₀)
  source := sourceRadical_isUnimodular F B
  target := targetRadical_isUnimodular F B σ
  massP := (normalizedRadicalMeasures_properties T₀ B σ μ).2.2.2.1
  massQ := (normalizedRadicalMeasures_properties T₀ B σ μ).2.2.2.2
  massM := (normalizedLeviMeasure_properties T₀ B).2.2
  common := commonRadicalPoint B σ
  mem z := ⟨commonRadicalPoint_mem_source B σ z, commonRadicalPoint_mem_target B σ z⟩
  front := forwardSlice F B σ μ
  back := reverseSlice F B σ μ
  ha := measurable_commonRadicalPoint B σ
  hb := measurable_forwardRadicalPoint B σ
  hc := measurable_reverseRadicalPoint B σ
  hab := targetRadicalMeasure_map_common_mul_forward B σ μ d₀
  hba := targetRadicalMeasure_map_forward_mul_common B σ μ d₀
  hac := sourceRadicalMeasure_map_common_mul_reverse B σ μ d₀
  δ m := NormalizedIntertwining.targetLeviModulus T₀ B σ m
  cV m := forwardInversionModulus T₀ B σ ((B.leviEquiv F.Carrier).symm m)
  ρ := weylPairingCoefficient T₀ B σ
  measurable := (ENNReal.continuous_coe.comp
    (Units.continuous_val.comp (continuous_targetLeviModulus T₀ B σ))).measurable
  mul m n := congrArg Units.val ((NormalizedIntertwining.targetLeviModulus T₀ B σ).map_mul m n)
  compact m hm := congrArg Units.val (targetLeviModulus_eq_one_of_mem_maximalCompact T₀ B σ m hm)
  radical m f hf := lintegral_targetRadical_conj T₀ B σ μ d₀ m f hf
  slice m f hf := by
    have h := lintegral_forwardRadical_conj T₀ B σ μ ((B.leviEquiv F.Carrier).symm m) f hf
    rw [show B.leviEmbedding F.Carrier ((B.leviEquiv F.Carrier).symm m) = m.val from
      congrArg Subtype.val ((B.leviEquiv F.Carrier).apply_symm_apply m)] at h
    exact h
  ratio m := halfModuli_mul_forwardInversionModulus T₀ B σ ((B.leviEquiv F.Carrier).symm m)
  half := half_product F B σ

/-- Only the two integral realizations remain to obtain paired integrals
for this permutation, even when the radicals have nontrivial intersection. -/
theorem pairedIntegrals {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ τ' : Representation ℂ (B.leviSubgroup F.Carrier) V}
    {J : ((standard F B).ind τ).IntertwiningMap ((Q₀).toParabolic.ind τ)}
    {J' : ((Q₀).toParabolic.ind τ').IntertwiningMap ((standard F B).ind τ')}
    (hj : (P₀).Realizes Q₀ τ (forwardQuotientMeasure F B σ μ) J)
    (hj' : (Q₀).Realizes P₀ τ' (reverseQuotientMeasure F B σ μ) J') :
    PairedIntegrals K₀ P₀ Q₀ τ τ' J J' := by
  let (S : Subgroup G₀) : SecondCountableTopology S :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace (B.leviSubgroup F.Carrier) :=
    (B.isClosed_leviSubgroup F.Carrier).locallyCompactSpace
  let : LocallyCompactSpace (B.unipotentSubgroup F.Carrier) :=
    (B.isClosed_unipotentSubgroup F.Carrier).locallyCompactSpace
  let : LocallyCompactSpace (targetRadical F B σ) :=
    (isClosed_targetRadical F B σ).locallyCompactSpace
  obtain ⟨h₁, h₂, h₃, _⟩ := normalizedRadicalMeasures_properties T₀ B σ μ
  obtain ⟨h₄, h₅, _⟩ := normalizedLeviMeasure_properties T₀ B
  have hd : d₀ ≠ ∞ := by
    have ho : IsOpen ((T₀).Integers : Set F.Carrier) :=
      (LocalFieldData.ofInstances F.Carrier).isOpen_integers
    exact ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ho.measure_pos μ ⟨0, (T₀).Integers.zero_mem⟩).ne')
  let : IsFiniteMeasureOnCompacts ν₀ := IsFiniteMeasureOnCompacts.smul _ hd
  exact PairedIntegrals.of_exchange (blockExchange F B σ μ) hj hj'

end Langlands.Endoscopy.GenericIntertwining.BlockModels
