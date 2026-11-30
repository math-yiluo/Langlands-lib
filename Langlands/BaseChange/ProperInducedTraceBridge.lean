import Langlands.BaseChange.EllipticOrbitalIntegral
import Langlands.BaseChange.PseudoCoefficient
import Langlands.BaseChange.TwistedCharacter
import Langlands.BaseChange.TwistedVanDijk.Proof
import Langlands.BaseChange.NormalizedParabolicConstantTerm
import Langlands.BaseChange.TwistedPaleyWiener
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.FiniteExtensionModuleTopology
import Langlands.AllField.Representation.Induction.BlockEquivalence
import Langlands.Representation.Classification.BernsteinUnitaryProductIrreducibilityProof
import Langlands.Representation.Classification.TemperedUnitarityProof
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Filtration.CentralEigenspaceSplitting
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Representation.Unitary.Basic
import Langlands.Group.GL.ParabolicQuotient

/-! # Levi tensor traces of test functions killing properly induced twisted traces -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear JacquetLanglands
open scoped NNReal

universe u v uW uG uV

/-! ## Changing the Haar measure -/

section Scaling

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The vanishing of a twisted trace does not depend on the Haar measure. -/
theorem twistedDistribution_eq_zero_of_isHaarMeasure (μ ν : Measure G) [μ.IsHaarMeasure]
    [ν.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (f : SchwartzBruhat G) (h : twistedDistribution ν ρ hρ A f = 0) :
    twistedDistribution μ ρ hρ A f = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, μ = c • ν :=
    ⟨Measure.haarScalarFactor μ ν, Measure.isMulLeftInvariant_eq_smul μ ν⟩
  have hact : Character.finiteRankIntegratedAction μ ρ hρ f =
      ((c : ℝ) : ℂ) • Character.finiteRankIntegratedAction ν ρ hρ f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    change Hecke.integratedAction μ ρ hρ.1 f w =
      ((c : ℝ) : ℂ) • Hecke.integratedAction ν ρ hρ.1 f w
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro L
    rw [map_sub, sub_eq_zero, map_smul, Hecke.integratedAction_dual,
      Hecke.integratedAction_dual, hc, integral_smul_nnreal_measure, NNReal.smul_def,
      Complex.real_smul, smul_eq_mul]
  rw [twistedDistribution_apply] at h ⊢
  have hsplit : (⟨(Character.finiteRankIntegratedAction μ ρ hρ f).val.comp A,
        (Character.finiteRankIntegratedAction μ ρ hρ f).property.comp_right A⟩ :
          finiteRankEnd V) =
      ((c : ℝ) : ℂ) • (⟨(Character.finiteRankIntegratedAction ν ρ hρ f).val.comp A,
        (Character.finiteRankIntegratedAction ν ρ hρ f).property.comp_right A⟩ :
          finiteRankEnd V) := by
    apply Subtype.ext
    change (Character.finiteRankIntegratedAction μ ρ hρ f).val.comp A =
      ((c : ℝ) : ℂ) • (Character.finiteRankIntegratedAction ν ρ hρ f).val.comp A
    rw [hact]
    rfl
  rw [hsplit, map_smul, h, smul_zero]

end Scaling

/-! ## Irreducibility of the normalized induction of tempered blocks -/

section Irreducible

variable {E : Type v} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- The normalized product induction of irreducible tempered block representations of
`GL_{n_i}(E)` is irreducible. -/
theorem isIrreducible_normalizedProductInduced_of_isTemperedRep {n : ℕ} (B : BlockShape n)
    {W : Fin B.length → Type uW} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (P : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (W i))
    (hirr : ∀ i, (P i).IsIrreducible) (htemp : ∀ i, IsTemperedRep (P i)) :
    ((LocalFieldData.ofInstances E).normalizedProductInduced B P).IsIrreducible := by
  let T := LocalFieldData.ofInstances E
  let p := CharZeroLocalField.residueChar E
  let : Fact p.Prime := ⟨CharZeroLocalField.residueChar_prime E⟩
  let L := CharZeroLocalField.padicField E
  let S : L.TopologicalData := CharZeroLocalField.topologicalData E
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size i)
  have hsm (i : Fin B.length) : IsSmooth (P i) := (htemp i).isAdmissible.1
  let A₀ (i : Fin B.length) : SmoothRep.{0, v, uW} ℂ (GeneralLinear (B.size i) E) :=
    SmoothRep.of (P i) (hsm i)
  let A (i : Fin B.length) : SmoothRep.{0, v, max uW v} ℂ (GeneralLinear (B.size i) E) :=
    SmoothRep.universeLift.{v} (A₀ i)
  have hAirr (i : Fin B.length) : (A i).representation.IsIrreducible :=
    (isIrreducible_universeLift_iff (P i)).mpr (hirr i)
  have hAt (i : Fin B.length) : S.IsTempered (A i).representation :=
    (isTemperedRep_iff_isTempered S _).mp
      ((isTemperedRep_iff_of_equiv (universeLiftEquiv.{v} (P i))).mp (htemp i))
  have hAu (i : Fin B.length) : IsUnitarizable (A i).representation :=
    glTemperedUnitarity.{v, max uW v} p L S (B.size i) (B.positive i) _ (A i).representation
      (hAirr i) (hAt i)
  have hB := Classification.bernsteinUnitaryProductIrreducibility.{v, uW} L S n B A
    (fun i => ⟨hAirr i, hAu i⟩)
  let e := T.normalizedProductInducedEquiv B (fun i => SmoothRep.universeLiftEquiv.{v} (A₀ i))
  change ((LocalFieldData.ofInstances E).normalizedProductInduced B P).Equiv
    (S.normalizedProductInduced B (fun i => (A i).representation)) at e
  exact (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mpr hB.1

end Irreducible

/-! ## The van Dijk data for the normalized twisted constant term -/

section VanDijkData

variable (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {n : ℕ} (B : BlockShape n)
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

/-- The Haar measure on the ambient unipotent radical giving `U ∩ K` volume one, transported
from `standardRadicalHaar` on the radical of the parabolic. -/
def ambientRadicalHaar : Measure (B.unipotentSubgroup E) :=
  haveI := LocalFieldTopology.t2Space E
  Measure.map (B.unipotentAmbientEquivContinuous E) (standardRadicalHaar E B)

instance ambientRadicalHaar_isHaarMeasure : (ambientRadicalHaar E B).IsHaarMeasure := by
  have := LocalFieldTopology.t2Space E
  exact (B.unipotentAmbientEquivContinuous E).isHaarMeasure_map (standardRadicalHaar E B)

theorem ambientRadicalHaar_integral :
    ambientRadicalHaar E B {y | (y : GeneralLinear n E) ∈ standardMaximalCompact E n} = 1 := by
  have := LocalFieldTopology.t2Space E
  have hm : Measurable (B.unipotentAmbientEquivContinuous E) :=
    (B.unipotentAmbientEquivContinuous E).continuous.measurable
  have hs : MeasurableSet {y : B.unipotentSubgroup E |
      (y : GeneralLinear n E) ∈ standardMaximalCompact E n} :=
    ((isOpen_standardMaximalCompact E n).preimage continuous_subtype_val).measurableSet
  rw [ambientRadicalHaar, Measure.map_apply hm hs]
  exact standardRadicalHaar_radicalCompact E B

/-- Integration over the ambient unipotent radical against `ambientRadicalHaar` is integration
over the radical of the parabolic against `standardRadicalHaar`. -/
theorem integral_ambientRadicalHaar (g : GeneralLinear n E → ℂ) :
    ∫ y, g (y : GeneralLinear n E) ∂(ambientRadicalHaar E B) =
      ∫ u, g ((u : B.parabolic E) : GeneralLinear n E) ∂(standardRadicalHaar E B) := by
  have := LocalFieldTopology.t2Space E
  let e := (B.unipotentAmbientEquivContinuous E).toHomeomorph.toMeasurableEquiv
  exact MeasureTheory.integral_map_equiv e (fun y : B.unipotentSubgroup E =>
    g (y : GeneralLinear n E))

/-- The normalized twisted constant term in the form of the twisted van Dijk formula: the
radical integral is over the ambient unipotent subgroup. -/
theorem normalizedTwistedParabolicConstantTerm_apply_ambient {F : Type u} [Field F]
    [TopologicalSpace F] [Algebra F E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
    (φ : SchwartzBruhat (GeneralLinear n E)) (x : B.Levi E) :
    normalizedTwistedParabolicConstantTerm E B σ φ x =
      ((LocalFieldData.ofInstances E).leviHalfModulus B x : ℂ) *
        ∫ y, ∫ κ, φ ((κ : GeneralLinear n E)⁻¹ * B.leviEmbedding E x *
          (y : GeneralLinear n E) * entrywiseAut σ n κ)
          ∂(standardCompactHaar E n) ∂(ambientRadicalHaar E B) := by
  rw [normalizedTwistedParabolicConstantTerm_apply,
    integral_ambientRadicalHaar E B (fun g => ∫ κ, φ ((κ : GeneralLinear n E)⁻¹ *
      B.leviEmbedding E x * g * entrywiseAut σ n κ) ∂(standardCompactHaar E n))]

end VanDijkData

/-! ## Vanishing of the Levi tensor traces -/

section Bridge

set_option linter.style.haveILetI false in
/-- Let `φ` be a Schwartz–Bruhat function on `GL_n(E)` whose twisted traces vanish on every
irreducible unnormalized induction `Ind_B(Ξ)` from an irreducible admissible σ-stable
representation `Ξ` of the Levi product of `B` (carrier in `Type uW`). Then the twisted trace
of the tensor product `P₁ ⊗ ⋯ ⊗ P_r` of irreducible admissible tempered σ-stable block
representations, for `A₁ ⊗ ⋯ ⊗ A_r`, vanishes at the normalized twisted constant term
`φ_{P,σ}`, for every Haar measure on the Levi. -/
theorem twistedDistribution_blockTensor_constantTerm_eq_zero
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {l : ℕ}
    (hE : IsCyclicAlgebra σ l) {n : ℕ} (B : BlockShape n) :
    letI : FiniteDimensional F E := hE.1
    letI := LocalField.FiniteExtension.valuativeRel F E
    letI := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space E n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
    letI : MeasurableSpace (B.Levi E) := borel _
    haveI : BorelSpace (B.Levi E) := ⟨rfl⟩
    haveI : ∀ i, T2Space (GeneralLinear (B.size i) E) := fun i =>
      LocalFieldTopology.generalLinear_t2Space E (B.size i)
    haveI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) E) := fun i =>
      LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size i)
    haveI : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) E) := fun i =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size i)
    ∀ (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear n E)),
      (∀ (X : Type uW) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi E) X),
        IsAdmissible Ξ → Ξ.IsIrreducible → IsLeviSigmaStable σ B Ξ →
        (Induction.smoothInduced (B.parabolic E)
          (Ξ.comp (B.leviProjection E))).IsIrreducible →
        ∀ (h : IsAdmissible
            (Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E))))
          (A' : SigmaIntertwiner σ n
            (Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E)))),
          twistedDistribution μ
            (Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E))) h
            A'.toLinearMap φ = 0) →
      ∀ (μM : Measure (B.Levi E)) [μM.IsHaarMeasure]
        (W : Fin B.length → Type uW) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
        (P : ∀ i, Representation ℂ (GeneralLinear (B.size i) E) (W i))
        (hP : ∀ i, IsAdmissible (P i)), (∀ i, (P i).IsIrreducible) →
        (∀ i, IsTemperedRep (P i)) → ∀ A : ∀ i, SigmaIntertwiner σ (B.size i) (P i),
          twistedDistribution μM (B.blockTensor P) (FiniteTensor.isAdmissible_external P hP)
            (leviTensorIntertwiner σ B A).toLinearMap
            (normalizedTwistedParabolicConstantTerm E B σ φ) = 0 := by
  letI : FiniteDimensional F E := hE.1
  letI := LocalField.FiniteExtension.valuativeRel F E
  letI := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  letI : MeasurableSpace (GeneralLinear n E) := borel _
  haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  haveI := LocalFieldTopology.generalLinear_t2Space E n
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
  haveI := LocalFieldTopology.generalLinear_secondCountableTopology E n
  letI : MeasurableSpace (B.Levi E) := borel _
  haveI : BorelSpace (B.Levi E) := ⟨rfl⟩
  haveI : ∀ i, T2Space (GeneralLinear (B.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_t2Space E (B.size i)
  haveI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size i)
  haveI : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size i)
  haveI : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) E) := fun i =>
    LocalFieldTopology.generalLinear_secondCountableTopology E (B.size i)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  intro μ _ φ hH μM _ W _ _ P hP hirr htemp A
  let T := LocalFieldData.ofInstances E
  -- The Levi representation `Ξ = δ_P^{1/2} ⊗ (P₁ ⊗ ⋯ ⊗ P_r)`.
  let Ξ := twist (T.leviHalfModulus B) (B.blockTensor P)
  have hΞadm : IsAdmissible Ξ :=
    (isAdmissible_twist_iff _ _ (T.isOpen_ker_leviHalfModulus B)).mpr
      (FiniteTensor.isAdmissible_external P hP)
  have hΞirr : Ξ.IsIrreducible := by
    refine (isIrreducible_twist_iff _ _).mpr ?_
    haveI : ∀ i, (P i).IsIrreducible := hirr
    exact FiniteTensor.isIrreducible_external P
      (fun i f => (admissibleSchur_scalarEndomorphism _ (hP i) (hirr i) f).exists)
  have hκσ : ∀ m, T.leviHalfModulus B (leviAut σ B m) = T.leviHalfModulus B m := by
    intro m
    apply Units.ext
    rw [LocalFieldData.leviHalfModulus_apply, LocalFieldData.leviHalfModulus_apply,
      leviModulus_leviAut]
  have hΞσ : IsLeviSigmaStable σ B Ξ :=
    ⟨twistTwistedIntertwiner (leviAut σ B) _ hκσ (leviTensorIntertwiner σ B A)⟩
  have hInd : (Induction.smoothInduced (B.parabolic E)
      (Ξ.comp (B.leviProjection E))).IsIrreducible :=
    isIrreducible_normalizedProductInduced_of_isTemperedRep B P hirr htemp
  have hadm : IsAdmissible (Induction.smoothInduced (B.parabolic E)
      (Ξ.comp (B.leviProjection E))) :=
    isAdmissible_normalizedProductInduced B P hP
  have h0 := hH (PiTensorProduct ℂ W) Ξ hΞadm hΞirr hΞσ hInd hadm
    (inducedSigmaIntertwiner σ B A)
  -- Normalized measures for the twisted van Dijk formula.
  let K := standardMaximalCompact E n
  have hKc : IsCompact (K : Set (GeneralLinear n E)) := isCompact_standardMaximalCompact E n
  have hKo : IsOpen (K : Set (GeneralLinear n E)) := isOpen_standardMaximalCompact E n
  let μG : Measure (GeneralLinear n E) := Measure.haarMeasure
    ⟨⟨K, hKc⟩, by rw [hKo.interior_eq]; exact ⟨1, K.one_mem⟩⟩
  have hμG1 : μG K = 1 := Measure.haarMeasure_self
  let MO : Set (B.Levi E) := {x | ∀ i, x i ∈ standardMaximalCompact E (B.size i)}
  have hMOeq : MO = Set.univ.pi fun i =>
      (standardMaximalCompact E (B.size i) : Set (GeneralLinear (B.size i) E)) := by
    ext x
    simp [MO]
  have hMOc : IsCompact MO := by
    rw [hMOeq]
    exact isCompact_univ_pi fun i => isCompact_standardMaximalCompact E (B.size i)
  have hMOo : IsOpen MO := by
    rw [hMOeq]
    exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_standardMaximalCompact E (B.size i)
  let μM₀ : Measure (B.Levi E) := Measure.haarMeasure
    ⟨⟨MO, hMOc⟩, by
      rw [hMOo.interior_eq]
      exact ⟨1, fun i => (standardMaximalCompact E (B.size i)).one_mem⟩⟩
  have hμM1 : μM₀ MO = 1 := Measure.haarMeasure_self
  have hVD := TwistedVanDijk.twistedVanDijk F E σ n B W P hP A μG μM₀ (ambientRadicalHaar E B)
    (standardCompactHaar E n) hμG1 hμM1 (ambientRadicalHaar_integral E B) φ
    (normalizedTwistedParabolicConstantTerm E B σ φ)
    (normalizedTwistedParabolicConstantTerm_apply_ambient E B σ φ)
  have h1 : twistedDistribution μG (T.normalizedProductInduced B P)
      (isAdmissible_normalizedProductInduced B P hP) (inducedSigmaIntertwiner σ B A).toLinearMap
      φ = 0 :=
    twistedDistribution_eq_zero_of_isHaarMeasure μG μ _ _ _ φ h0
  rw [hVD] at h1
  exact twistedDistribution_eq_zero_of_isHaarMeasure μM μM₀ _ _ _ _ h1

end Bridge

end Langlands.BaseChange
