import Langlands.Representation.Archimedean.ContinuousCoinducedDiscreteDecomposition
import Langlands.Representation.Archimedean.ContinuousCoinducedImaginaryRealization
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisRankOneNormOneCompactPicture
import Langlands.Shimura.PEL.HarrisRankOneRealTwist

/-! # Unitary rank-one compact pictures on the signed norm-one Harris group -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField ContRepresentation MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean
open scoped _root_.InnerProductSpace

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {r : ℕ}
  (D : CentralSimpleUnitaryData E F A (r + 1))
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) (hr : 0 < r)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "P" => harrisRealIsotropicLineStabilizer D C hr
local notation "P₁" => harrisNormOneIsotropicLineStabilizer D C hr
local notation "Kc" => harrisNormOneCompact D C

private def normOneStabilizerToReal (p : P₁) : P :=
  ⟨p.val.val, p.property⟩

theorem isClosed_harrisNormOneIsotropicLineStabilizer : IsClosed (P₁ : Set G₁) :=
  (isClosed_harrisRealIsotropicLineStabilizer D C hr).preimage continuous_subtype_val

/-- The relative logarithm on the signed norm-one stabilizer. -/
def harrisNormOneRankOneLog : P₁ →ₜ* Multiplicative (Fin 1 → ℝ) where
  toFun p := Multiplicative.ofAdd (fun _ => harrisRealRankOneLogWeight D C hr p.val.val)
  map_one' := by
    change Multiplicative.ofAdd (fun _ : Fin 1 => harrisRealRankOneLogWeight D C hr 1) = 1
    rw [harrisRealRankOneLogWeight_one]
    rfl
  map_mul' p q := by
    change (fun _ : Fin 1 => harrisRealRankOneLogWeight D C hr (p.val.val * q.val.val)) =
      fun _ => harrisRealRankOneLogWeight D C hr p.val.val + harrisRealRankOneLogWeight D C hr q.val.val
    funext j
    exact harrisRealRankOneLogWeight_mul_left D C hr (normOneStabilizerToReal D C hr p) q.val.val
  continuous_toFun := continuous_ofAdd.comp <| continuous_pi fun _ =>
    (continuous_harrisRealRankOneLogWeight D C hr).comp
      (continuous_subtype_val.comp continuous_subtype_val)

theorem harrisNormOneRankOneLog_eq_one_of_compact (p : P₁) (hp : p.val ∈ Kc) :
    harrisNormOneRankOneLog D C hr p = 1 := by
  have hk : p.val.val ∈ harrisCompactFactor D C :=
    (harrisNormOneCompactEquivCompactFactor D C ⟨p.val, hp⟩).property
  have hz : harrisRealRankOneLogWeight D C hr p.val.val = 0 := by
    simpa only [one_mul, harrisRealRankOneLogWeight_one] using
      harrisRealRankOneLogWeight_mul_right D C hr 1 p.val.val hk
  change Multiplicative.ofAdd (fun _ : Fin 1 => harrisRealRankOneLogWeight D C hr p.val.val) = 1
  rw [hz]
  rfl

theorem harrisNormOneRankOneLog_eq_one_of_center (p : P₁)
    (hp : p.val.val ∈ Subgroup.center G) :
    harrisNormOneRankOneLog D C hr p = 1 := by
  let q := normOneStabilizerToReal D C hr p
  have h := congrArg (fun z : ℂˣ => (z : ℂ))
    (harrisRealRankOneTwist_eq_one_of_center D C hr 1 q hp)
  rw [harrisRealRankOneTwist_coe, one_mul, ← Complex.ofReal_exp] at h
  have hz : harrisRealRankOneLogWeight D C hr q.val = 0 := by
    simpa only [Real.log_exp, Real.log_one] using
      congrArg Real.log (Complex.ofReal_injective h)
  change Multiplicative.ofAdd (fun _ : Fin 1 => harrisRealRankOneLogWeight D C hr q.val) = 1
  rw [hz]
  rfl

attribute [local instance] AlgebraInvolution.points_t2Space

variable [Module.Finite ℚ A]

local instance : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
local instance : LocallyCompactSpace P₁ :=
  (isClosed_harrisNormOneIsotropicLineStabilizer D C hr).locallyCompactSpace
private local instance : SecondCountableTopology G₁ := secondCountableTopology_normOne σ

variable {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {π : ContRepresentation ℂ (harrisNormOneIsotropicLineStabilizer D C hr) V}
  {τ : ContRepresentation ℂ (harrisNormOneIsotropicLineStabilizer D C hr ⊓
    harrisNormOneCompact D C : Subgroup (normOne D.rationalInvolution)) V}
variable (hτ : ∀ p : (harrisNormOneIsotropicLineStabilizer D C hr ⊓
  harrisNormOneCompact D C : Subgroup (normOne D.rationalInvolution)),
  τ p = π (Subgroup.inclusion inf_le_left p))
variable (hπ : Continuous fun x : harrisNormOneIsotropicLineStabilizer D C hr × V => π x.1 x.2)

local notation "φ" => subgroupInclusionHom (show (P₁ ⊓ Kc : Subgroup G₁) ≤ Kc from inf_le_right)
local notation "Sections" => τ.coindV φ

/-- The compact action on the actual signed norm-one group for the
one-dimensional relative parameter. -/
def harrisNormOneRankOneCompactAction :
    (Fin 1 → ℂ) → ContRepresentation ℂ G₁ Sections :=
  coinducedExponentialTwistCompact hτ
    (surjective_harrisNormOneIsotropicLineStabilizer_mul_compact D C hr)
    (harrisNormOneRankOneLog D C hr)
    (fun p => harrisNormOneRankOneLog_eq_one_of_compact D C hr
      (Subgroup.inclusion inf_le_left p) p.property.2)
    (isClosed_harrisNormOneIsotropicLineStabilizer D C hr)
    (isCompact_harrisNormOneCompact D C) hπ

set_option maxHeartbeats 400000 in
/-- With the normalized inducing norm, the rank-one compact picture
has a discrete unitary Hilbert realization at every imaginary parameter. -/
theorem exists_harrisNormOneRankOneUnitaryRealization
    [FiniteDimensional ℂ V] (μ : Measure G₁) [μ.IsHaarMeasure]
    (hmod : ∀ (p : P₁) (v : V), ‖π p v‖ ^ 2 = (modularCharacter p : ℝ) * ‖v‖ ^ 2)
    (t : Fin 1 → ℝ) :
    ∃ (H : Type (max w h)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (β : G₁ →* (H →L[ℂ] H)) (J : Sections →L[ℂ] H),
      IsContinuousRepresentation β ∧
      (∀ g x y, ⟪β g x, β g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      Function.Injective J ∧ DenseRange J ∧ HasOrthogonalIrreducibleDecomposition β ∧
      ∀ g f, J (harrisNormOneRankOneCompactAction D C hr hτ hπ
        (fun i => (t i : ℂ) * Complex.I) g f) = β g (J f) := by
  unfold harrisNormOneRankOneCompactAction
  let hP := isClosed_harrisNormOneIsotropicLineStabilizer D C hr
  let hK := isCompact_harrisNormOneCompact D C
  let hPK := surjective_harrisNormOneIsotropicLineStabilizer_mul_compact D C hr
  let logP := harrisNormOneRankOneLog D C hr
  have hlog (p : (P₁ ⊓ Kc : Subgroup G₁)) : logP (Subgroup.inclusion inf_le_left p) = 1 :=
    harrisNormOneRankOneLog_eq_one_of_compact D C hr _ p.property.2
  let : μ.IsMulRightInvariant := isMulRightInvariant_normOne D C μ
  let : MeasurableSpace P₁ := borel P₁
  let : BorelSpace P₁ := ⟨rfl⟩
  let μP : Measure P₁ := haar
  let : μP.IsHaarMeasure := inferInstanceAs (IsHaarMeasure (haar : Measure P₁))
  have h := coinducedExponentialTwistUnitaryRealization («P» := P₁) (K := Kc) (π := π) (τ := τ)
    logP hτ hPK hlog hP hK hπ
  unfold CoinducedExponentialTwistUnitaryRealizationStatement at h
  obtain ⟨H, hNorm, hInner, hComplete, β, J, hβ, hunit, hinj, hdense, hact⟩ := h μ μP hmod t
  let : CompactSpace Kc := isCompact_iff_compactSpace.mp hK
  let ν : Measure Kc := haarMeasure ⊤
  let : ν.IsHaarMeasure := inferInstanceAs (IsHaarMeasure (haarMeasure ⊤ : Measure Kc))
  let : IsProbabilityMeasure ν := ⟨by
    change (haarMeasure ⊤ : Measure Kc) Set.univ = 1
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact haarMeasure_self⟩
  have hdisc := coinducedExponentialTwist_discreteDecomposition («P» := P₁) (K := Kc) («σ» := τ)
    (π := π) hτ hPK logP hlog hP hπ μ (fun i => (t i : ℂ) * Complex.I)
    β hβ J hinj hdense hact ν (dense_harrisNormOneCompact_finiteWeights D C) hunit
  exact ⟨H, hNorm, hInner, hComplete, β, J, hβ, hunit, hinj, hdense, hdisc, hact⟩

end Langlands.Shimura.KottwitzReal
