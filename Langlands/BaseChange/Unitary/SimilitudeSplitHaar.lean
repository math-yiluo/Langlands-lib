import Langlands.BaseChange.Unitary.SimilitudeSplitLevel
import Langlands.BaseChange.Unitary.SimilitudeSatake
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.Shimura.Unitary.KottwitzSplitChartMeasureNormalization
import Langlands.Group.GL.FiniteProductCartan
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Normalized Haar measures in split similitude coordinates -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology Langlands.RankinSelberg

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

section IntegralHaar

variable {S : Type*} [CommRing S] [topology : TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  (O : Subring S) (ho : IsOpen (O : Set S)) (hc : IsCompact (O : Set S))

section Linear

variable {n : ℕ} [MeasurableSpace (GeneralLinear n S)] [BorelSpace (GeneralLinear n S)]

/-- The general linear Haar measure giving the integral general linear group mass one. -/
abbrev integralLinearHaar : Measure (GeneralLinear n S) :=
  normalizedCompactOpenHaar (GeneralLinearGroup.integralOpenSubgroup (Fin n) O ho)
    (GeneralLinearGroup.isCompact_integralOpenSubgroup (Fin n) O ho hc)

@[simp] theorem integralLinearHaar_integralSubgroup :
    integralLinearHaar (n := n) O ho hc (GeneralLinearGroup.integralSubgroup (Fin n) O) = 1 :=
  Measure.haarMeasure_self

end Linear

variable [MeasurableSpace Sˣ] [BorelSpace Sˣ]

/-- The multiplier Haar measure giving the integral units mass one. -/
abbrev integralScalarHaar : Measure Sˣ :=
  normalizedCompactOpenHaar ⟨O.toSubmonoid.units, Submonoid.isOpen_units ho⟩
    (Submonoid.units_isCompact hc)

@[simp] theorem integralScalarHaar_integralUnits :
    integralScalarHaar O ho hc O.toSubmonoid.units = 1 :=
  Measure.haarMeasure_self

end IntegralHaar

namespace SimilitudeModel.SplitCoefficients

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n} (P : C.SplitCoefficients)
  [MeasurableSpace (GeneralLinear n S)] [BorelSpace (GeneralLinear n S)]
  [MeasurableSpace Sˣ] [BorelSpace Sˣ]
  [SecondCountableTopology (GeneralLinear n S)] [SecondCountableTopology Sˣ]
  [LocallyCompactSpace Sˣ]

/-- In split coordinates the normalized similitude Haar measure is the product of the two
normalized factor measures. -/
theorem normalizedHaar_eq_prod (O : Subring S) (hO : ∀ x : S, HasCompactPowers x ↔ x ∈ O)
    (ho : IsOpen (O : Set S)) (hc : IsCompact (O : Set S)) :
    C.normalizedHaar = Measure.map P.groupEquiv.symm
      ((integralLinearHaar O ho hc).prod (integralScalarHaar O ho hc)) := by
  let : SecondCountableTopology C.G := P.groupEquiv.toHomeomorph.secondCountableTopology
  have : C.normalizedHaar.IsHaarMeasure := by
    unfold SimilitudeModel.normalizedHaar
    infer_instance
  refine Langlands.Shimura.KottwitzLocal.eq_map_symm_of_measure_eq_one P.groupEquiv
    C.normalizedHaar _ (C.K.subgroup : Set C.G) C.K.openSubgroup.isOpen.measurableSet
    C.normalizedHaar_K ?_
  rw [show P.groupEquiv.symm ⁻¹' (C.K.subgroup : Set C.G) =
    (GeneralLinearGroup.integralSubgroup (Fin n) O : Set (GeneralLinear n S)) ×ˢ
      (O.toSubmonoid.units : Set Sˣ) from Set.ext fun p => by
        simpa using P.mem_K_iff O hO (P.groupEquiv.symm p)]
  rw [Measure.prod_prod, integralLinearHaar_integralSubgroup, integralScalarHaar_integralUnits,
    mul_one]

end SimilitudeModel.SplitCoefficients

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F) (n : ℕ)

local instance (i : E.I) : T2Space (E.B i) := (E.localData i).fieldT2
local instance : Fintype E.I := Fintype.ofFinite E.I

/-- General linear group coordinates indexed by the fields of the coefficient algebra. -/
abbrev linearEquivPi : GeneralLinear n E.L ≃ₜ* ∀ i, GeneralLinear n (E.B i) :=
  GeneralLinear.generalLinearEquivPi n (RingEquiv.refl E.L) continuous_id continuous_id

/-- Over the cyclic coefficient algebra, normalized general linear Haar is the product of the
volume-one general linear Haar measures of its fields. -/
theorem integralLinearHaar_eq_pi
    [MeasurableSpace (GeneralLinear n E.L)] [BorelSpace (GeneralLinear n E.L)]
    [∀ i, MeasurableSpace (GeneralLinear n (E.B i))] [∀ i, BorelSpace (GeneralLinear n (E.B i))] :
    integralLinearHaar (n := n) E.integralCoefficients E.isOpen_integralCoefficients
      E.isCompact_integralCoefficients =
    Measure.map (E.linearEquivPi n).symm (Measure.pi fun i =>
      let T := E.localData i
      integralLinearHaar (topology := (inferInstance : TopologicalSpace (E.B i))) T.Integers
        T.isOpen_integers T.isCompact_integers) := by
  let (i : E.I) : SecondCountableTopology (GeneralLinear n (E.B i)) :=
    LocalFieldTopology.generalLinear_secondCountableTopology (E.B i) n
  let (i : E.I) : LocallyCompactSpace (GeneralLinear n (E.B i)) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace (E.B i) n
  let : SecondCountableTopology (GeneralLinear n E.L) :=
    (E.linearEquivPi n).toHomeomorph.secondCountableTopology
  let : LocallyCompactSpace (GeneralLinear n E.L) :=
    (E.linearEquivPi n).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let K := GeneralLinearGroup.integralOpenSubgroup (Fin n) E.integralCoefficients
    E.isOpen_integralCoefficients
  refine Langlands.Shimura.KottwitzLocal.eq_map_symm_of_measure_eq_one (E.linearEquivPi n)
    _ _ (K : Set (GeneralLinear n E.L)) K.isOpen.measurableSet
    (integralLinearHaar_integralSubgroup _ _ _) ?_
  let Kfield (i : E.I) := GeneralLinearGroup.integralSubgroup (Fin n) (E.localData i).Integers
  have hpre : (E.linearEquivPi n).symm ⁻¹' (K : Set (GeneralLinear n E.L)) =
      univ.pi (fun i => (Kfield i : Set (GeneralLinear n (E.B i)))) := by
    ext p
    obtain ⟨g, rfl⟩ := (E.linearEquivPi n).surjective p
    simp only [mem_preimage, ContinuousMulEquiv.symm_apply_apply, mem_univ_pi]
    change ((∀ a b i, (g a b) i ∈ (E.localData i).Integers) ∧
      (∀ a b i, (g⁻¹ a b) i ∈ (E.localData i).Integers)) ↔
      ∀ i, (∀ a b, (g a b) i ∈ (E.localData i).Integers) ∧
        (∀ a b, (g⁻¹ a b) i ∈ (E.localData i).Integers)
    exact ⟨fun h i => ⟨fun a b => h.1 a b i, fun a b => h.2 a b i⟩,
      fun h => ⟨fun a b i => (h i).1 a b, fun a b i => (h i).2 a b⟩⟩
  rw [hpre, Measure.pi_pi]
  simp [Kfield]

/-- Every general linear Haar measure normalized at the integral points of the coefficient
algebra is right invariant. -/
theorem integralLinearHaar_isMulRightInvariant
    [MeasurableSpace (GeneralLinear n E.L)] [BorelSpace (GeneralLinear n E.L)] :
    (integralLinearHaar (n := n) E.integralCoefficients E.isOpen_integralCoefficients
      E.isCompact_integralCoefficients).IsMulRightInvariant := by
  let (i : E.I) : MeasurableSpace (GeneralLinear n (E.B i)) := borel _
  let (i : E.I) : BorelSpace (GeneralLinear n (E.B i)) := ⟨rfl⟩
  let (i : E.I) : SecondCountableTopology (GeneralLinear n (E.B i)) :=
    LocalFieldTopology.generalLinear_secondCountableTopology (E.B i) n
  let (i : E.I) : LocallyCompactSpace (GeneralLinear n (E.B i)) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace (E.B i) n
  let μ (i : E.I) := integralLinearHaar (n := n) (E.localData i).Integers
    (E.localData i).isOpen_integers (E.localData i).isCompact_integers
  have (i : E.I) : (μ i).IsMulRightInvariant :=
    generalLinear_isMulRightInvariant (E.B i) n (μ i)
  rw [E.integralLinearHaar_eq_pi n]
  exact QuotientIntegration.isMulRightInvariant_map (E.linearEquivPi n).symm (Measure.pi μ)

end UnramifiedEtaleCoordinates

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum F n) (P : D.base.SplitCoefficients)

local instance : T2Space F := localField_t2 F
local instance (i : D.extension.I) : T2Space (D.extension.B i) :=
  localField_t2 (D.extension.B i)

/-- The volume-one Haar measure on the base in general linear and multiplier coordinates. -/
theorem base_normalizedHaar_eq_prod
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] :
    let T := LocalFieldData.ofInstances F
    D.base.normalizedHaar = Measure.map P.groupEquiv.symm
      ((integralLinearHaar (topology := ‹TopologicalSpace F›) T.Integers
        T.isOpen_integers T.isCompact_integers).prod
        (integralScalarHaar (topology := ‹TopologicalSpace F›) T.Integers
          T.isOpen_integers T.isCompact_integers)) := by
  let T := LocalFieldData.ofInstances F
  let : SecondCountableTopology F := T.secondCountableTopology
  let : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : SecondCountableTopology Fᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology Fˣ := Units.isInducing_embedProduct.secondCountableTopology
  exact P.normalizedHaar_eq_prod T.Integers (HasCompactPowers.iff_mem_integers T)
    T.isOpen_integers T.isCompact_integers

/-- The volume-one Haar measure over the cyclic algebra in general linear and multiplier
coordinates. -/
theorem upper_normalizedHaar_eq_prod
    [MeasurableSpace (GeneralLinear n D.extension.L)] [BorelSpace (GeneralLinear n D.extension.L)]
    [MeasurableSpace D.extension.Lˣ] [BorelSpace D.extension.Lˣ] :
    let E := D.extension
    D.upper.normalizedHaar = Measure.map (D.upperSplitCoefficients P).groupEquiv.symm
      ((integralLinearHaar E.integralCoefficients E.isOpen_integralCoefficients
        E.isCompact_integralCoefficients).prod
        (integralScalarHaar E.integralCoefficients E.isOpen_integralCoefficients
          E.isCompact_integralCoefficients)) := by
  let E := D.extension
  let (i : E.I) : SecondCountableTopology (E.B i) := (E.localData i).secondCountableTopology
  let : SecondCountableTopology E.L := inferInstanceAs (SecondCountableTopology (∀ i, E.B i))
  let : SecondCountableTopology E.Lᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology E.Lˣ := Units.isInducing_embedProduct.secondCountableTopology
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) E.L) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → E.L))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) E.L)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology (GeneralLinear n E.L) :=
    Units.isInducing_embedProduct.secondCountableTopology
  exact (D.upperSplitCoefficients P).normalizedHaar_eq_prod E.integralCoefficients
    E.hasCompactPowers_iff E.isOpen_integralCoefficients E.isCompact_integralCoefficients

include P in
/-- The volume-one Haar measure on the split base group is right invariant. -/
theorem base_normalizedHaar_isMulRightInvariant : D.base.normalizedHaar.IsMulRightInvariant := by
  borelize (GeneralLinear n F) Fˣ
  let T := LocalFieldData.ofInstances F
  let μ : Measure (GeneralLinear n F) := integralLinearHaar (topology := ‹TopologicalSpace F›)
    T.Integers T.isOpen_integers T.isCompact_integers
  let ν : Measure Fˣ := integralScalarHaar (topology := ‹TopologicalSpace F›)
    T.Integers T.isOpen_integers T.isCompact_integers
  let : SecondCountableTopology F := T.secondCountableTopology
  let : SecondCountableTopology Fᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology Fˣ := Units.isInducing_embedProduct.secondCountableTopology
  have : μ.IsMulRightInvariant := generalLinear_isMulRightInvariant F n μ
  rw [D.base_normalizedHaar_eq_prod P]
  exact QuotientIntegration.isMulRightInvariant_map P.groupEquiv.symm (μ.prod ν)

include P in
/-- The volume-one Haar measure on the split group over the cyclic algebra is right invariant. -/
theorem upper_normalizedHaar_isMulRightInvariant : D.upper.normalizedHaar.IsMulRightInvariant := by
  let E := D.extension
  borelize (GeneralLinear n E.L) E.Lˣ
  let μ : Measure (GeneralLinear n E.L) := integralLinearHaar E.integralCoefficients
    E.isOpen_integralCoefficients E.isCompact_integralCoefficients
  let ν : Measure E.Lˣ := integralScalarHaar E.integralCoefficients
    E.isOpen_integralCoefficients E.isCompact_integralCoefficients
  let (i : E.I) : SecondCountableTopology (E.B i) := (E.localData i).secondCountableTopology
  let : SecondCountableTopology E.L := inferInstanceAs (SecondCountableTopology (∀ i, E.B i))
  let : SecondCountableTopology E.Lᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  let : SecondCountableTopology E.Lˣ := Units.isInducing_embedProduct.secondCountableTopology
  have : μ.IsMulRightInvariant := E.integralLinearHaar_isMulRightInvariant n
  rw [D.upper_normalizedHaar_eq_prod P]
  exact QuotientIntegration.isMulRightInvariant_map (D.upperSplitCoefficients P).groupEquiv.symm
    (μ.prod ν)

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
