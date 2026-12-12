import Langlands.BaseChange.CyclicOrdinaryGermFieldTransport

/-! # Ordinary compact germ expansions with transported measures -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands LocalClassField MeasureTheory QuotientIntegration TraceFormula
  Unramified ValuativeRel

universe u v w

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Ordinary compact germ existence is the degree-one specialization of cyclic germ
existence. The additive Haar measure can be chosen independently of the quotient. -/
theorem cyclicOrdinaryCompactGermAtRank {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {n s b : ℕ} (hn : 0 < n) (hN : b * (1 * s) = n)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure]
    (hμ : μ (standardMaximalCompact F.Carrier n) = 1)
    (a : ℤ) (ha : Int.gcd (b : ℤ) a = 1) (c : F.Carrierˣ)
    (hc : F.canonicalTopologicalData.ord (c : F.Carrier) = -a)
    (γ : GeneralLinear n F.Carrier) (hγ : IsRegularSemisimple γ)
    (hs : γ ∈ compactSlopeSet n c b)
    (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer γ))) (hν : IsCompatible (glCentralizer γ) μ μT ν) :
    ∃ germs, IsCyclicCompactGermExpansion.{u,u} F hN Nat.one_pos
      (Nat.pos_of_mul_pos_right (hN.symm ▸ hn)) hπ 1 μ γ ν a c germs := by
  have hker : (1 : F.Carrierˣ →* Circle).ker = normSubgroup F.Carrier F.Carrier := by
    rw [MonoidHom.ker_one]
    symm
    apply top_le_iff.mp
    intro x _
    exact ⟨x, Units.ext (by
      change Algebra.norm F.Carrier (x : F.Carrier) = x
      rw [Algebra.norm_self, MonoidHom.id_apply])⟩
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
  have hN' : b * (Module.finrank F.Carrier F.Carrier * s) = n := by
    rw [Module.finrank_self, hN]
  obtain ⟨germs, hexp⟩ := cyclicCompactGermAtRank.{u,u} F F rfl
    1 continuous_const hker hn hN' hπ μF hμF μ hμ a ha c hc γ hγ hs μT ν hν
  exact ⟨germs, by simpa only [Module.finrank_self] using hexp⟩

/-- Transport a slope-zero ordinary expansion through a field isomorphism,
using the pullbacks of the three measures. -/
def CyclicOrdinaryCompactGermTransportStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (e : F.Carrier ≃ₐ[Padic p] E.Carrier) {n s : ℕ} (hN : 1 * (1 * s) = n + 1)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {π' : 𝒪[E.Carrier]} (hπ' : Irreducible π')
    (μ' : Measure (GeneralLinear (n + 1) E.Carrier)) [μ'.IsHaarMeasure],
    μ' (standardMaximalCompact E.Carrier (n + 1)) = 1 →
    ∀ (γ : GeneralLinear (n + 1) F.Carrier),
    IsRegularSemisimple γ → γ ∈ compactSlopeSet (n + 1) 1 1 →
    let φ := padicMatrixFieldEquiv F E e (n + 1)
    let eT := twistedCentralizerEquiv φ (.id _) (.id _) (fun _ => rfl) γ
    let η := twistedOrbitQuotientEquiv φ (.id _) (.id _) (fun _ => rfl) γ
    ∀ (μT' : Measure (glCentralizer (φ γ))) [μT'.IsHaarMeasure] [μT'.IsMulRightInvariant]
      (ν' : Measure (LeftQuotient (glCentralizer (φ γ)))),
      IsCompatible (glCentralizer (φ γ)) μ' μT' ν' →
      let μ := μ'.map φ.symm
      let μT := μT'.map eT.symm
      let ν := ν'.map η.symm
      letI := φ.symm.isHaarMeasure_map μ'
      letI := isMulRightInvariant_map eT.symm μT'
      μ (standardMaximalCompact F.Carrier (n + 1)) = 1 ∧
      IsCompatible (glCentralizer γ) μ μT ν ∧
      ∀ germs, IsCyclicCompactGermExpansion.{v,w} E hN Nat.one_pos Nat.one_pos hπ' 1 μ'
        (φ γ) ν' 0 1 germs →
      IsCyclicCompactGermExpansion.{u,u} F hN Nat.one_pos Nat.one_pos hπ 1 μ γ ν 0 1 germs

set_option maxHeartbeats 1500000 in
theorem cyclicOrdinaryCompactGermTransport :
    CyclicOrdinaryCompactGermTransportStatement.{u,v,w} := by
  intro p _ F E e n s hN π hπ π' hπ' μ' _ hμ' γ hγ hs φ eT η μT' _ _ ν' hν' μ μT ν
  let : μ.IsHaarMeasure := φ.symm.isHaarMeasure_map μ'
  let : μT.IsHaarMeasure := eT.symm.isHaarMeasure_map μT'
  let : μT.IsMulRightInvariant := isMulRightInvariant_map eT.symm μT'
  have hμ : μ (standardMaximalCompact F.Carrier (n + 1)) = 1 := by
    have hφinv : Measurable (⇑φ.symm) := φ.symm.continuous.measurable
    change (μ'.map φ.symm) (standardMaximalCompact F.Carrier (n + 1)) = 1
    rw [Measure.map_apply hφinv (isCompact_standardMaximalCompact F.Carrier _).measurableSet]
    convert hμ' using 1
    congr 1
    ext x
    change φ.symm x ∈ standardMaximalCompact F.Carrier (n + 1) ↔
      x ∈ standardMaximalCompact E.Carrier (n + 1)
    rw [← padicMatrixFieldEquiv_mem_standardMaximalCompact_iff F E e, φ.apply_symm_apply]
  have heT (t : glCentralizer (φ γ)) : (eT.symm t).val = φ.symm t.val := by
    apply φ.injective
    change (eT (eT.symm t)).val = φ (φ.symm t.val)
    rw [eT.apply_symm_apply, φ.apply_symm_apply]
  have hη (x : GeneralLinear (n + 1) E.Carrier) :
      η.symm (Quotient.mk _ x) = Quotient.mk _ (φ.symm x) := by
    apply η.injective
    rw [η.apply_symm_apply]
    change _ = twistedOrbitQuotientEquiv φ (.id _) (.id _) (fun _ => rfl) γ
      (Quotient.mk _ (φ.symm x))
    rw [twistedOrbitQuotientEquiv_mk, φ.apply_symm_apply]
  have hν : IsCompatible (glCentralizer γ) μ μT ν :=
    isCompatible_map_equiv φ.symm _ _ eT.symm heT η.symm hη μ' μT' ν' hν'
  refine ⟨hμ, hν, fun germs hg => ?_⟩
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  have hc : F.canonicalTopologicalData.ord ((1 : F.Carrierˣ) : F.Carrier) = -(0 : ℤ) := by
    simp only [Units.val_one, PadicField.TopologicalData.ord_one, neg_zero]
  obtain ⟨g, hgF⟩ := cyclicOrdinaryCompactGermAtRank.{u} F (Nat.succ_pos n) hN hπ
    μ hμ 0 (by decide) 1 hc γ hγ hs μT ν hν
  have hνmap : ν.map η = ν' := by
    have hη₁ : Measurable (⇑η) := η.continuous.measurable
    have hη₂ : Measurable (⇑η.symm) := η.symm.continuous.measurable
    change (ν'.map η.symm).map η = ν'
    rw [Measure.map_map hη₁ hη₂, η.self_comp_symm, Measure.map_id]
  have heq := cyclicOrdinaryGermFieldTransport.{u,v,u,w} p F E e hN hπ hπ' μ μ'
    γ ν g germs hgF (hνmap.symm ▸ hg)
  exact heq ▸ hgF

#check CyclicOrdinaryCompactGermTransportStatement.{u,v,w}

end Langlands.BaseChange
