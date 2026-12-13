import Langlands.Global.SimilitudeBasisTamagawaProduct
import Langlands.Global.UnitFundamentalDomain

noncomputable section

open MeasureTheory MeasureTheory.Measure Module NumberField Set
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Shimura
  Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
  Langlands.GroupScheme Langlands.QuotientIntegration
open scoped ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

open scoped CategoryTheory.MonObj TensorProduct
attribute [local instance] finiteAdelicBorel
variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ A

private local instance (σ ρ : AlgebraInvolution ℚ B) :
    MeasurableSpace (σ.realSpecialUnitaryUnits ρ) := borel _
private local instance (σ ρ : AlgebraInvolution ℚ B) :
    BorelSpace (σ.realSpecialUnitaryUnits ρ) := ⟨rfl⟩

private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.realSlice := by
  let : SecondCountableTopology (ρ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology ρ ℝ
  exact TopologicalSpace.Subtype.secondCountableTopology _
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.FiniteAdelicPoints :=
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  KottwitzLocal.points_secondCountableTopology ρ Af
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance (ρ : AlgebraInvolution ℚ B) : LocallyCompactSpace ρ.FiniteAdelicPoints :=
  ρ.points_locallyCompactSpace Af

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind} {a : Bˣ} {ha : σ (a : B) = a}

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "F" => AlgebraInvolution.rationalFixedCenter σ
local notation "E" => RationalCenter B

private local instance : FiniteDimensional F B := Module.Finite.of_restrictScalars_finite ℚ F B

local notation "U" => UnitaryAlgebra.groupScheme E (asFirstKind σ.overRationalFixedCenter)
local notation "U'" => UnitaryAlgebra.groupScheme E
  (asFirstKind (AlgebraInvolution.adjoint σ.overRationalFixedCenter a ha))
local notation "e" => AlgebraInvolution.normMultiplierSliceKernelSpecialUnitaryEquiv b σ hσ
local notation "e'" =>
  AlgebraInvolution.twistNormMultiplierSliceKernelSpecialUnitaryEquiv b σ hσ a ha
local notation "Eprod" => σ.rationalNormMultiplierSliceKernelProductEquiv b hσ
local notation "Eprod'" => σ.rationalTwistNormMultiplierSliceKernelProductEquiv b hσ a ha
local notation "eI" => σ.rationalNormMultiplierRealKernelEquiv hσ
local notation "eI'" => σ.rationalTwistNormMultiplierRealKernelEquiv hσ a ha
local notation "pF" => rationalFiniteNormMultiplierMap σ hσ
local notation "qF" => rationalTwistFiniteNormMultiplierMap σ hσ a ha
local notation "pI" => MonoidHom.comp (rationalNormMultiplierMap σ hσ ℝ)
  (Subgroup.subtype (realSlice σ))
local notation "qI" => MonoidHom.comp (rationalTwistNormMultiplierMap σ hσ ℝ a ha)
  (Subgroup.subtype (realSlice (τ)))
private local instance : MeasurableSpace (pI).ker := borel _
private local instance : BorelSpace (pI).ker := ⟨rfl⟩
private local instance : MeasurableSpace (qI).ker := borel _
private local instance : BorelSpace (qI).ker := ⟨rfl⟩
private local instance : MeasurableSpace (pF).ker := borel _
private local instance : BorelSpace (pF).ker := ⟨rfl⟩
private local instance : MeasurableSpace (qF).ker := borel _
private local instance : BorelSpace (qF).ker := ⟨rfl⟩

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open Langlands.Global.LeftCosetSpace

set_option maxHeartbeats 1300000 in
theorem isHaarMeasure_specialUnitaryBasisProduct {n : ℕ}
    (β : Basis (Fin n) ℚ σ.rationalSpecialUnitaryLie) (ν : Measure (pF).ker) [ν.IsHaarMeasure] :
    (specialUnitaryBasisProduct b (hσ := hσ) β ν).IsHaarMeasure := by
  let : LocallyCompactSpace (pF).ker :=
    (σ.isClosed_rationalNormMultiplierMap_ker hσ b Af).locallyCompactSpace
  let : SecondCountableTopology (pF).ker := TopologicalSpace.Subtype.secondCountableTopology _
  let : SigmaFinite ν := SigmaFinite.of_isFiniteMeasureOnCompacts ν
  let : (σ.realSpecialUnitaryBasisHaar σ β).IsHaarMeasure := σ.isHaarMeasure_realSpecialUnitaryBasisHaar σ β
  let realPart := (σ.realSpecialUnitaryBasisHaar σ β).map (eI).symm
  let : realPart.IsHaarMeasure := (eI).symm.isHaarMeasure_map _
  let : (realPart.prod ν).IsHaarMeasure := Measure.prod.instIsHaarMeasure realPart ν
  let : ((realPart.prod ν).map (Eprod).symm).IsHaarMeasure := (Eprod).symm.isHaarMeasure_map _
  exact (e).isHaarMeasure_map ((realPart.prod ν).map (Eprod).symm)

set_option maxHeartbeats 1300000 in
theorem isHaarMeasure_twistSpecialUnitaryBasisProduct {n : ℕ}
    (β : Basis (Fin n) ℚ (τ).rationalSpecialUnitaryLie) (ν : Measure (qF).ker) [ν.IsHaarMeasure] :
    (twistSpecialUnitaryBasisProduct b (hσ := hσ) (a := a) (ha := ha) β ν).IsHaarMeasure := by
  let : LocallyCompactSpace (qF).ker :=
    (σ.isClosed_rationalTwistNormMultiplierMap_ker hσ b Af a ha).locallyCompactSpace
  let : SecondCountableTopology (qF).ker := TopologicalSpace.Subtype.secondCountableTopology _
  let : SigmaFinite ν := SigmaFinite.of_isFiniteMeasureOnCompacts ν
  let : (σ.realSpecialUnitaryBasisHaar (τ) β).IsHaarMeasure :=
    σ.isHaarMeasure_realSpecialUnitaryBasisHaar (τ) β
  let realPart := (σ.realSpecialUnitaryBasisHaar (τ) β).map (eI').symm
  let : realPart.IsHaarMeasure := (eI').symm.isHaarMeasure_map _
  let : (realPart.prod ν).IsHaarMeasure := Measure.prod.instIsHaarMeasure realPart ν
  let : ((realPart.prod ν).map (Eprod').symm).IsHaarMeasure := (Eprod').symm.isHaarMeasure_map _
  exact (e').isHaarMeasure_map ((realPart.prod ν).map (Eprod').symm)

local notation "K" v:max => FiniteCompletion ℚ v
private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) : Algebra ℚ (K v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
local notation "p" v:max => AlgebraInvolution.rationalNormMultiplierMap σ hσ (K v)
local notation "p'" v:max => AlgebraInvolution.rationalTwistNormMultiplierMap σ hσ (K v) a ha
set_option quotPrecheck false in
local notation "hk" => fun v (x : (pF).ker) =>
  (AlgebraInvolution.mem_rationalFiniteNormMultiplierMap_ker_iff σ hσ x.val).mp x.property v
set_option quotPrecheck false in
local notation "hk'" => fun v (x : (qF).ker) =>
  (AlgebraInvolution.mem_rationalTwistFiniteNormMultiplierMap_ker_iff σ hσ a ha x.val).mp x.property v

variable (σ hσ a ha)

/-- A special unitary adelic measure expressed in a rational Lie basis with
local basis normalization at the finite places. -/
def IsSpecialUnitaryBasisMeasure
    (Λ : Subring B) (m : Measure (AdelicGroupPoints F U)) : Prop :=
  ∃ (n : ℕ) (β : Basis (Fin n) ℚ σ.rationalSpecialUnitaryLie) (ν : Measure (pF).ker),
    σ.IsSpecialUnitaryBasisFiniteProduct pF (fun v => p v) hk Λ β ν ∧
    specialUnitaryBasisProduct (finBasis ℚ B) (hσ := hσ) β ν = m

/-- The basis normalization for a hermitian twist, over the same fixed field. -/
def IsTwistSpecialUnitaryBasisMeasure
    (Λ : Subring B) (m : Measure (AdelicGroupPoints F U')) : Prop :=
  ∃ (n : ℕ) (β : Basis (Fin n) ℚ (τ).rationalSpecialUnitaryLie) (ν : Measure (qF).ker),
    (τ).IsSpecialUnitaryBasisFiniteProduct qF (fun v => p' v) hk' Λ β ν ∧
    twistSpecialUnitaryBasisProduct (finBasis ℚ B) (hσ := hσ) (a := a) (ha := ha) β ν = m

set_option maxHeartbeats 2000000 in
/-- Unit fundamental domains for the two special unitary basis products
suffice for the similitude covolume comparison. -/
theorem unitarySimilitudeInnerTwistCovolume_of_unitFundamentalDomain
    (hvol : ∀ (R : Type) [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R] [IsSimpleRing R]
      (ρ : AlgebraInvolution ℚ R) (hρ : ρ.IsSecondKind) (u : Rˣ) (hu : ρ (u : R) = u)
      (L : Subring R), ρ.IsStableOrder L →
      (∀ m, ρ.IsSpecialUnitaryBasisMeasure hρ L m → HasUnitFundamentalDomain (rationalSubgroup _ _) m) ∧
      (∀ m, ρ.IsTwistSpecialUnitaryBasisMeasure hρ u hu L m →
        HasUnitFundamentalDomain (rationalSubgroup _ _) m)) :
    UnitarySimilitudeInnerTwistCovolumeStatement := by
  apply unitarySimilitudeInnerTwistCovolume_of_fullSpecialUnitaryTrace
  intro R _ _ _ _ ρ hρ u hu L hL D hD
  let β := finBasis ℚ ρ.rationalSpecialUnitaryLie
  let β' := finBasis ℚ (ρ.hermitianTwist u hu).rationalSpecialUnitaryLie
  obtain ⟨ν, ν', hν, hν', h, h'⟩ := D.exists_basisFiniteProduct hL β β' hD
  obtain ⟨h₁, h₂⟩ := hvol R ρ hρ u hu L hL
  let := hν.1
  let := hν'.1
  let := isHaarMeasure_specialUnitaryBasisProduct (finBasis ℚ R) (hσ := hρ) β ν
  let := isHaarMeasure_twistSpecialUnitaryBasisProduct (finBasis ℚ R) (hσ := hρ)
    (a := u) (ha := hu) β' ν'
  obtain ⟨ζ, hζ, hmass⟩ := exists_compatible_count_of_unitFundamentalDomain _
    (isDiscrete_rationalSubgroup _ _) (specialUnitaryBasisProduct (finBasis ℚ R) (hσ := hρ) β ν)
    (h₁ _ ⟨_, β, ν, hν, rfl⟩)
  obtain ⟨ζ', hζ', hmass'⟩ := exists_compatible_count_of_unitFundamentalDomain _
    (isDiscrete_rationalSubgroup _ _) (twistSpecialUnitaryBasisProduct (finBasis ℚ R)
      (hσ := hρ) (a := u) (ha := hu) β' ν') (h₂ _ ⟨_, β', ν', hν', rfl⟩)
  rw [← h, ← h']
  exact ⟨ζ, ζ', hζ, hζ', hmass.trans hmass'.symm⟩

end Langlands.Shimura.AlgebraInvolution
