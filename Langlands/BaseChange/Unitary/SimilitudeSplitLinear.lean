import Langlands.BaseChange.Unitary.SimilitudeEtaleTopology
import Langlands.BaseChange.Unitary.SimilitudeSplitHaar
import Langlands.BaseChange.Unitary.SimilitudeSplitNorm
import Langlands.BaseChange.TwistedCharacterRegularValuesReduction

/-! # The general linear and rank-one factors of a split similitude group -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

/-- Scalar units as the topological group of matrix units of size one. -/
def scalarGeneralLinearEquiv (S : Type*) [CommRing S] [TopologicalSpace S] :
    Sˣ ≃ₜ* GeneralLinear 1 S where
  toMulEquiv := scalarGeneralLinear S
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_matrix fun _ _ => Units.continuous_val,
      continuous_matrix fun _ _ => Units.continuous_coe_inv⟩
  continuous_invFun := Units.continuous_iff.mpr
    ⟨(continuous_apply_apply 0 0).comp
        (Units.continuous_val : Continuous ((↑) : GeneralLinear 1 S → Matrix (Fin 1) (Fin 1) S)),
      (continuous_apply_apply 0 0).comp
        (Units.continuous_coe_inv : Continuous
          (fun x : GeneralLinear 1 S => (↑x⁻¹ : Matrix (Fin 1) (Fin 1) S)))⟩

theorem scalarGeneralLinearEquiv_mem_integralSubgroup_iff {S : Type*}
    [CommRing S] [TopologicalSpace S] (O : Subring S) (x : Sˣ) :
    scalarGeneralLinearEquiv S x ∈ GeneralLinearGroup.integralSubgroup (Fin 1) O ↔
      x ∈ O.toSubmonoid.units := by
  rw [GeneralLinearGroup.mem_integralSubgroup, Submonoid.mem_units_iff]
  change ((∀ _ _ : Fin 1, x.val ∈ O) ∧ (∀ _ _ : Fin 1, x.inv ∈ O)) ↔ x.val ∈ O ∧ x.inv ∈ O
  exact ⟨fun h => ⟨h.1 0 0, h.2 0 0⟩, fun h => ⟨fun _ _ => h.1, fun _ _ => h.2⟩⟩

namespace SimilitudeModel.SplitCoefficients

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}
  (P : C.SplitCoefficients)

/-- Split coordinates with the multiplier expressed as a general linear matrix of size one. -/
def groupLinearEquiv : C.G ≃ₜ* GeneralLinear n S × GeneralLinear 1 S :=
  let e := scalarGeneralLinearEquiv S
  P.groupEquiv.trans
    { toMulEquiv := (MulEquiv.refl _).prodCongr e.toMulEquiv
      continuous_toFun := continuous_fst.prodMk (e.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (e.symm.continuous.comp continuous_snd) }

@[simp] theorem groupLinearEquiv_fst (g : C.G) :
    (P.groupLinearEquiv g).1 = (P.groupEquiv g).1 := rfl

@[simp] theorem groupLinearEquiv_snd (g : C.G) :
    (P.groupLinearEquiv g).2 = scalarGeneralLinear S (C.multiplier g) := rfl

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem groupLinearEquiv_mem_K_iff (O : Subring S) (hO : ∀ x : S, HasCompactPowers x ↔ x ∈ O)
    (g : C.G) :
    g ∈ C.K.subgroup ↔
      (P.groupLinearEquiv g).1 ∈ GeneralLinearGroup.integralSubgroup (Fin n) O ∧
      (P.groupLinearEquiv g).2 ∈ GeneralLinearGroup.integralSubgroup (Fin 1) O := by
  rw [P.mem_K_iff O hO]
  exact and_congr_right (fun _ => (scalarGeneralLinearEquiv_mem_integralSubgroup_iff O _).symm)

/-- Normalized similitude Haar in the two general linear factors. -/
theorem normalizedHaar_eq_prod_linear
    [MeasurableSpace (GeneralLinear n S)] [BorelSpace (GeneralLinear n S)]
    [MeasurableSpace (GeneralLinear 1 S)] [BorelSpace (GeneralLinear 1 S)]
    [SecondCountableTopology (GeneralLinear n S)] [SecondCountableTopology (GeneralLinear 1 S)]
    (O : Subring S) (hO : ∀ x : S, HasCompactPowers x ↔ x ∈ O)
    (ho : IsOpen (O : Set S)) (hc : IsCompact (O : Set S)) :
    C.normalizedHaar = Measure.map P.groupLinearEquiv.symm
      ((integralLinearHaar (n := n) O ho hc).prod (integralLinearHaar (n := 1) O ho hc)) := by
  let : SecondCountableTopology C.G := P.groupLinearEquiv.toHomeomorph.secondCountableTopology
  let K := GeneralLinearGroup.integralOpenSubgroup (Fin 1) O ho
  have hK : IsCompact (K : Set (GeneralLinear 1 S)) :=
    GeneralLinearGroup.isCompact_integralOpenSubgroup (Fin 1) O ho hc
  let : LocallyCompactSpace (GeneralLinear 1 S) :=
    hK.locallyCompactSpace_of_mem_nhds_of_group (K.isOpen.mem_nhds K.one_mem)
  have : C.normalizedHaar.IsHaarMeasure := by unfold SimilitudeModel.normalizedHaar; infer_instance
  refine Langlands.Shimura.KottwitzLocal.eq_map_symm_of_measure_eq_one P.groupLinearEquiv
    C.normalizedHaar _ (C.K.subgroup : Set C.G) C.K.openSubgroup.isOpen.measurableSet
    C.normalizedHaar_K ?_
  rw [show P.groupLinearEquiv.symm ⁻¹' (C.K.subgroup : Set C.G) =
    (GeneralLinearGroup.integralSubgroup (Fin n) O : Set (GeneralLinear n S)) ×ˢ
      (GeneralLinearGroup.integralSubgroup (Fin 1) O : Set (GeneralLinear 1 S)) from
      Set.ext fun p => by
        change P.groupLinearEquiv.symm p ∈ C.K.subgroup ↔
          p.1 ∈ GeneralLinearGroup.integralSubgroup (Fin n) O ∧
          p.2 ∈ GeneralLinearGroup.integralSubgroup (Fin 1) O
        simpa only [ContinuousMulEquiv.apply_symm_apply] using
          P.groupLinearEquiv_mem_K_iff O hO (P.groupLinearEquiv.symm p)]
  rw [Measure.prod_prod, integralLinearHaar_integralSubgroup, integralLinearHaar_integralSubgroup,
    mul_one]

end SimilitudeModel.SplitCoefficients

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F)

theorem continuous_algebraMap : Continuous (algebraMap F E.L) :=
  continuous_pi fun i => E.continuous_componentAlgebraMap i

theorem linear_secondCountableTopology (r : ℕ) : SecondCountableTopology (GeneralLinear r E.L) := by
  let (i : E.I) : SecondCountableTopology (GeneralLinear r (E.B i)) :=
    LocalFieldTopology.generalLinear_secondCountableTopology (E.B i) r
  exact (E.linearEquivPi r).toHomeomorph.secondCountableTopology

theorem linear_locallyCompactSpace (r : ℕ) : LocallyCompactSpace (GeneralLinear r E.L) := by
  let (i : E.I) : LocallyCompactSpace (GeneralLinear r (E.B i)) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace (E.B i) r
  exact (E.linearEquivPi r).toHomeomorph.isClosedEmbedding.locallyCompactSpace

end UnramifiedEtaleCoordinates

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)
  (P : D.base.SplitCoefficients)

omit [NeZero n] in
theorem splitGroupLinearEquiv_baseChange (g : D.base.G) :
    (D.upperSplitCoefficients P).groupLinearEquiv (D.baseChange g) =
      (P.groupLinearEquiv g).map (Langlands.BaseChange.baseChange F D.extension.L n)
        (Langlands.BaseChange.baseChange F D.extension.L 1) := by
  have h := congrArg Prod.fst (D.splitGroupEquiv_baseChange P g)
  exact Prod.ext h rfl

theorem splitGroupLinearEquiv_action (g : D.upper.G) :
    (D.upperSplitCoefficients P).groupLinearEquiv (D.action g) =
      ((D.upperSplitCoefficients P).groupLinearEquiv g).map
        (entrywiseAut D.generator n) (entrywiseAut D.generator 1) := by
  have h := congrArg Prod.fst (D.splitGroupEquiv_action P g)
  refine Prod.ext h ?_
  change scalarGeneralLinear D.extension.L (D.upper.multiplier (D.action g)) =
    entrywiseAut D.generator 1 (scalarGeneralLinear D.extension.L (D.upper.multiplier g))
  rw [D.action_multiplier]
  rfl

include P in
theorem continuous_action_of_split : Continuous D.action := by
  let := D.extension.isModuleTopology
  let e := (D.upperSplitCoefficients P).groupLinearEquiv
  have h : Continuous (fun g : D.upper.G =>
      (entrywiseAut D.generator n (e g).1, entrywiseAut D.generator 1 (e g).2)) :=
    ((continuous_entrywiseAut_of_isModuleTopology D.generator n).comp
      (continuous_fst.comp e.continuous)).prodMk
      ((continuous_entrywiseAut_of_isModuleTopology D.generator 1).comp
        (continuous_snd.comp e.continuous))
  have he (g : D.upper.G) : e.symm (entrywiseAut D.generator n (e g).1,
      entrywiseAut D.generator 1 (e g).2) = D.action g := by
    have he' : e (D.action g) = (entrywiseAut D.generator n (e g).1,
        entrywiseAut D.generator 1 (e g).2) := D.splitGroupLinearEquiv_action P g
    rw [← he', e.symm_apply_apply]
  have hcomp : Continuous (fun g : D.upper.G =>
      e.symm (entrywiseAut D.generator n (e g).1, entrywiseAut D.generator 1 (e g).2)) :=
    e.symm.continuous.comp h
  simpa only [he] using hcomp

/-- Norm association for the split similitude group is norm association in both general
linear factors. -/
theorem isNormOf_iff_linear (γ : D.base.G) (δ : D.upper.G) :
    D.IsNormOf γ δ ↔
      IsNormAssociated D.generator D.degree ((D.upperSplitCoefficients P).groupLinearEquiv δ).1
        (P.groupLinearEquiv γ).1 ∧
      IsNormAssociated D.generator D.degree ((D.upperSplitCoefficients P).groupLinearEquiv δ).2
        (P.groupLinearEquiv γ).2 := by
  rw [D.isNormOf_iff_split P, SimilitudeModel.SplitCoefficients.groupLinearEquiv_fst,
    SimilitudeModel.SplitCoefficients.groupLinearEquiv_fst,
    SimilitudeModel.SplitCoefficients.groupLinearEquiv_snd,
    SimilitudeModel.SplitCoefficients.groupLinearEquiv_snd, D.isNormAssociated_scalarGeneralLinear_iff P,
    and_comm]

/-- A split similitude element is a norm if and only if both its coordinates are norms. -/
theorem exists_isNormOf_iff_linear (γ : D.base.G) :
    (∃ δ, D.IsNormOf γ δ) ↔
      IsNorm D.generator D.degree (P.groupLinearEquiv γ).1 ∧
      IsNorm D.generator D.degree (P.groupLinearEquiv γ).2 := by
  constructor
  · rintro ⟨δ, hδ⟩
    have h := (D.isNormOf_iff_linear P γ δ).mp hδ
    exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let e := (D.upperSplitCoefficients P).groupLinearEquiv
    refine ⟨e.symm (a, b), (D.isNormOf_iff_linear P _ _).mpr ?_⟩
    change IsNormAssociated _ _ (e (e.symm (a, b))).1 _ ∧
      IsNormAssociated _ _ (e (e.symm (a, b))).2 _
    rw [e.apply_symm_apply]
    exact ⟨ha, hb⟩

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
