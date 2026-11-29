import Langlands.BaseChange.CuspFormOrbitalVanishing
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.OrdinaryWeylOrbit
import Langlands.TraceFormula.IntegrableUnipotentOrbitalVanishing

/-! # Nonelliptic orbital vanishing from two-block constant terms -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasureTheory QuotientIntegration TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section TwoBlock

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  {n : ℕ}

variable [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [SecondCountableTopology (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

local notation "G" => GeneralLinear n F

private theorem orbitalIntegral_eq_zero_of_integrable_twoBlock
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {B : BlockShape n} (hB : B.length = 2) (m : B.Levi F)
    (hm : Pairwise fun i j => IsCoprime (m i).val.charpoly (m j).val.charpoly)
    (δ : G) (hδ : δ = B.leviEmbedding F m)
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μH : Measure (glCentralizer δ)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer δ)))
    (hν : IsCompatible (glCentralizer δ) μG μH ν)
    {f : G → ℂ} (hf : Measurable f)
    (hInt : Integrable (twistedOrbitFunction (MonoidHom.id G) δ f) ν)
    (hcusp : ∀ μ : Measure (B.unipotentSubgroup F), μ.IsHaarMeasure →
      ∀ x y : G, ∫ u : B.unipotentSubgroup F, f (x * (u : G) * y) ∂μ = 0) :
    orbitalIntegral δ ν f = 0 := by
  subst δ
  let U := B.unipotentSubgroup F
  have hU : IsClosed (U : Set G) := B.isClosed_unipotentSubgroup F
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let μU : Measure U := Measure.haar
  have : μU.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  have : μU.IsMulRightInvariant := by
    constructor
    intro u
    have hmul : (· * u) = (u * ·) := funext fun v =>
      Subtype.ext (B.mul_comm_of_mem_unipotentSubgroup hB v.property u.property)
    rw [hmul, map_mul_left_eq_self]
  refine twistedOrbitalIntegral_eq_zero_of_integrable_unipotent (MonoidHom.id G)
    continuous_id _ μG μH ν hν K hK U hU μU ?_ ?_ hf hInt ?_
  · intro t ht u hu
    have hN := B.leviSubgroup_le_normalizer_unipotentSubgroup F
      (glCentralizer_le_leviSubgroup B m hm ht)
    exact (Subgroup.mem_normalizer_iff.1 hN u).1 hu
  · exact exists_isCompact_glCentralizer_mem_unipotent_mul B m hm
  · exact integral_unipotent_conj_eq_zero hB m hm μU hcusp

end TwoBlock

/-- Vanishing of two-sided constant terms along the standard two-block radicals
implies vanishing of the ordinary nonelliptic orbital integrals of a measurable test
function. Orbital integrals use the total Bochner convention. -/
def TwoBlockConstantTermOrbitalVanishingStatement.{u} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ), 0 < n →
    let G := GeneralLinear n F
    letI : MeasurableSpace G := borel G
    haveI : BorelSpace G := ⟨rfl⟩
    ∀ (μG : Measure G) [μG.IsHaarMeasure] (f : G → ℂ), Measurable f →
      (∀ (B : BlockShape n), B.length = 2 →
        ∀ (μU : Measure (B.unipotentSubgroup F)), μU.IsHaarMeasure →
          ∀ x y : G, ∫ u : B.unipotentSubgroup F, f (x * (u : G) * y) ∂μU = 0) →
      OrbitalIntegralsVanishOffElliptic μG f

theorem twoBlockConstantTermOrbitalVanishing.{u} :
    TwoBlockConstantTermOrbitalVanishingStatement.{u} := by
  intro F _ _ _ _ n hn G μG _ f hf hcusp γ hreg hell μγ _ _ νγ hν
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  have := generalLinear_haar_rightInvariant F n μG
  let θ := MonoidHom.id G
  by_cases hInt : Integrable (twistedOrbitFunction θ γ f) νγ
  · obtain ⟨K, hK, -⟩ := LocalFieldTopology.generalLinear_compactOpen F n Set.univ Filter.univ_mem
    obtain ⟨k, hk, hkn, g, m, hg, -, -, hm⟩ :=
      exists_twoBlock_of_regularSemisimple_of_not_regularElliptic hn γ hreg hell
    let μ := Measure.map (twistedCentralizerConj θ γ g) μγ
    have : μ.IsMulRightInvariant :=
      isMulRightInvariant_map_continuousMulEquiv (twistedCentralizerConj θ γ g) μγ
    have : μ.IsHaarMeasure := (twistedCentralizerConj θ γ g).isHaarMeasure_map μγ
    have hν' := isCompatible_map_twistedConj θ γ g μγ μ μG rfl νγ hν
    obtain ⟨hInt', heq⟩ := twistedOrbitalIntegral_map_conj θ γ g νγ f
    change twistedOrbitalIntegral θ γ νγ f = 0
    rw [← heq]
    exact orbitalIntegral_eq_zero_of_integrable_twoBlock K hK
      (B := ProductLeviChamber.twoBlock n k hk hkn) rfl m hm (twistedConj θ g γ) hg
      μG μ _ hν' hf (hInt'.mpr hInt)
      (hcusp (ProductLeviChamber.twoBlock n k hk hkn) rfl)
  · exact integral_undef hInt

universe u

/-- The ordinary orbital vanishing predicate also gives vanishing of the inner
integral in the Weyl formula for any regular nonelliptic torus point. -/
theorem WeylTorus.integral_ordinaryOrbitMap_eq_zero_of_orbitalIntegralsVanishOffElliptic
    {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    {μG : Measure (GeneralLinear n F)} {f : GeneralLinear n F → ℂ}
    (hf : OrbitalIntegralsVanishOffElliptic μG f)
    (T : WeylTorus F n) (t : T.regularPoints) (ht : ¬ IsRegularElliptic t.val.val)
    (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient T.val)) (hν : IsCompatible T.val μG μT ν) :
    (∫ q, f (T.ordinaryOrbitMap (q, t)) ∂ν) = 0 := by
  let γ := t.val.val
  have htransfer (H : Subgroup (GeneralLinear n F)) (hH : glCentralizer γ = H)
      (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
      (νH : Measure (LeftQuotient H)) (hνH : IsCompatible H μG μH νH)
      (orbit : LeftQuotient H → GeneralLinear n F)
      (horbit : ∀ x, orbit (leftQuotientMap H x) = x⁻¹ * γ * x) :
      (∫ q, f (orbit q) ∂νH) = 0 := by
    subst H
    rw [← hf γ t.property ht μH νH hνH]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | h x =>
      change f (orbit (leftQuotientMap (glCentralizer γ) x)) = f (x⁻¹ * γ * x)
      rw [horbit]
  exact htransfer T.val (T.glCentralizer_eq_of_regularPoint t) μT ν hν
    (fun q => T.ordinaryOrbitMap (q, t)) (fun x => T.ordinaryOrbitMap_mk x t)

end Langlands.BaseChange
