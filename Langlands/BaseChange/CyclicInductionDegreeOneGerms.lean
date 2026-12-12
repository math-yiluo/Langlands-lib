import Langlands.BaseChange.CyclicOrdinaryCompactGermTransport
import Langlands.BaseChange.HoweFactorizationOrdinaryLowerData
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.BaseChange.CyclicInductionRegularFactor

/-! # Degree-one comparison of slope-zero compact germs -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasureTheory QuotientIntegration Unramified ValuativeRel

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem discriminant_reindex_finCongr {K : Type*} [Field K] {n l : ℕ}
    (h : n = l) (g : GeneralLinear n K) :
    weylDiscriminant (GeneralLinear.reindex (R := K) (finCongr h) g) = weylDiscriminant g := by
  subst l
  have hg : GeneralLinear.reindex (R := K) (finCongr (rfl : n = n)) g = g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rw [hg]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)

local notation "L" => F.Carrier
local notation "M" => E.Carrier

/-- In degree one, restriction identifies the two normalized slope-zero
compact germ families with matched centralizer measures. -/
def CyclicInductionDegreeOneGermsStatement : Prop :=
  ∀ [Algebra L M] [IsScalarTower (Padic p) L M] [FiniteDimensional L M]
    {n : ℕ} (h : n + 1 = (n + 1) * 1)
    (b : Module.Basis (Fin 1) L M) (σ : M ≃ₐ[L] M), IsCyclicAlgebra σ 1 →
    ∀ (κ : Lˣ →* Circle), κ.ker = LocalClassField.normSubgroup L M →
    ∀ (e₀ : M), e₀ ≠ 0 →
    ∀ (γ' : GeneralLinear (n + 1) M) (γ : GeneralLinear (n + 1) L),
    restrictionEmbeddingAtRank b h γ' = γ → IsRegularSemisimple γ' →
    γ' ∈ compactSlopeSet (n + 1) 1 1 →
    ∀ {π : 𝒪[L]} (hπ : Irreducible π) {π' : 𝒪[M]} (hπ' : Irreducible π')
      (μ : Measure (GeneralLinear (n + 1) L)) [μ.IsHaarMeasure]
      (μ' : Measure (GeneralLinear (n + 1) M)) [μ'.IsHaarMeasure],
    μ (standardMaximalCompact L (n + 1)) = 1 →
    μ' (standardMaximalCompact M (n + 1)) = 1 →
    ∀ (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
      (μT' : Measure (glCentralizer γ')) [μT'.IsHaarMeasure] [μT'.IsMulRightInvariant],
    μT.map Subtype.val = μT'.map (fun x : glCentralizer γ' => restrictionEmbeddingAtRank b h x.val) →
    ∀ (ν : Measure (LeftQuotient (glCentralizer γ)))
      (ν' : Measure (LeftQuotient (glCentralizer γ'))),
    IsCompatible (glCentralizer γ) μ μT ν →
    IsCompatible (glCentralizer γ') μ' μT' ν' →
    let hN : 1 * (1 * (n + 1)) = n + 1 := by simp
    ∀ (g g' : (n + 1).Partition → ℂ),
    IsCyclicCompactGermExpansion.{u,v} F hN Nat.one_pos Nat.one_pos hπ κ μ γ ν 0 1 g →
    IsCyclicCompactGermExpansion.{v,v} E hN Nat.one_pos Nat.one_pos hπ' 1 μ' γ' ν' 0 1 g' →
    ∀ β, inductionTransferFactor b κ σ e₀ γ' * g β = g' β

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem cyclicInductionDegreeOneGerms : CyclicInductionDegreeOneGermsStatement.{u,v} F E := by
  classical
  intro _ _ _ n h b σ hσ κ hκ e₀ he₀ γ' γ hγ hreg hs π hπ π' hπ' μ _ μ' _
    hμ hμ' μT _ _ μT' _ _ hMap ν ν' hν hν' hN g g' hg hg' β
  let e : L ≃ₐ[Padic p] M :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom (Padic p) L M)
      ((Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hσ.2.1)
  have he (a : L) : e a = algebraMap L M a := rfl
  have heN (a : L) : Algebra.norm L (e a) = a := by
    rw [he, Algebra.norm_algebraMap, hσ.2.1, pow_one]
  have hκ₁ : κ = 1 := by
    apply MonoidHom.ext
    intro a
    change κ a = 1
    rw [← MonoidHom.mem_ker, hκ]
    refine ⟨Units.map e.toRingHom.toMonoidHom a, ?_⟩
    apply Units.ext
    exact heN (a : L)
  subst κ
  let φ := padicMatrixFieldEquiv E F e.symm (n + 1)
  have hφ (x : GeneralLinear (n + 1) M) : restrictionEmbeddingAtRank b h x = φ x :=
    restrictionEmbeddingAtRank_eq_map_of_one e.toRingEquiv he rfl b h x
  have hγφ : γ = φ γ' := hγ.symm.trans (hφ γ')
  clear hγ
  subst γ
  let eT := twistedCentralizerEquiv φ (.id _) (.id _) (fun _ => rfl) γ'
  let η := twistedOrbitQuotientEquiv φ (.id _) (.id _) (fun _ => rfl) γ'
  have heT (t : glCentralizer (φ γ')) : (eT.symm t).val = φ.symm t.val := by
    apply φ.injective
    change (eT (eT.symm t)).val = φ (φ.symm t.val)
    rw [eT.apply_symm_apply, φ.apply_symm_apply]
  have hMap' : μT.map Subtype.val =
      μT'.map (fun x : glCentralizer γ' => φ x.val) := by
    simpa only [hφ] using hMap
  have hc' : IsClosed (glCentralizer γ' : Set (GeneralLinear (n + 1) M)) :=
    TraceFormula.isClosed_twistedCentralizer (MonoidHom.id _) continuous_id γ'
  have hνT : μT' = μT.map eT.symm := by
    apply (MeasurableEmbedding.subtype_coe hc'.measurableSet).map_injective
    have hme : Measurable eT.symm := eT.symm.continuous.measurable
    have hmf : Measurable φ.symm := φ.symm.continuous.measurable
    have hmg : Measurable φ := φ.continuous.measurable
    symm
    calc
      _ = μT.map (fun x : glCentralizer (φ γ') => (eT.symm x).val) :=
        Measure.map_map measurable_subtype_coe hme
      _ = μT.map (φ.symm ∘ Subtype.val) := congrArg (fun f => μT.map f) (funext heT)
      _ = (μT.map Subtype.val).map φ.symm := (Measure.map_map hmf measurable_subtype_coe).symm
      _ = _ := by
        rw [hMap']
        refine (Measure.map_map hmf (hmg.comp measurable_subtype_coe)).trans ?_
        exact congrArg (fun f => μT'.map f) (funext fun x => φ.symm_apply_apply x.val)
  have ht := cyclicOrdinaryCompactGermTransport.{v,u,v} p E F e.symm hN hπ' hπ μ hμ
    γ' hreg hs μT ν hν
  have hν'new : IsCompatible (glCentralizer γ') (μ.map φ.symm) μT' (ν.map η.symm) :=
    hνT.symm ▸ ht.2.1
  let : (μ.map φ.symm).IsHaarMeasure := φ.symm.isHaarMeasure_map μ
  have hμeq : μ.map φ.symm = μ' := by
    have h := Measure.isMulLeftInvariant_eq_smul (μ.map φ.symm) μ'
    have hmass := congrArg (fun m : Measure (GeneralLinear (n + 1) M) =>
      m (standardMaximalCompact M (n + 1))) h
    have hm : (μ.map φ.symm) (standardMaximalCompact M (n + 1)) = 1 := ht.1
    simp only [hm, hμ', Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hmass
    have hscalar : Measure.haarScalarFactor (μ.map φ.symm) μ' = 1 := by exact_mod_cast hmass.symm
    simpa only [hscalar, one_smul] using h
  have hν'new' : IsCompatible (glCentralizer γ') μ' μT' (ν.map η.symm) := hμeq ▸ hν'new
  let : LocallyCompactSpace (glCentralizer γ') := hc'.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer γ') := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : μT'.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μT'
  have hνEq : ν' = ν.map η.symm := by
    simpa only [one_smul] using hν'.eq_smul_of_subgroup_smul hc' hν'new' (c := 1) (by simp)
  have hExp : IsCyclicCompactGermExpansion.{v,v} E hN Nat.one_pos Nat.one_pos hπ' 1 μ' γ' ν' 0 1 g := by
    subst μ' ν'
    exact ht.2.2 g hg
  have hc : E.canonicalTopologicalData.ord ((1 : Mˣ) : M) = -(0 : ℤ) := by
    simp only [Units.val_one, PadicField.TopologicalData.ord_one, neg_zero]
  have hCoeff := cyclicCompactGermUniqueness.{v,v,v} E hN Nat.one_pos Nat.one_pos hπ'
    1 μ' μ' γ' ν' 0 1 1 hc hc g g' hExp hg'
  have hρ : restrictionEmbedding b (n + 1) γ' =
      GeneralLinear.reindex (R := L) (finCongr h) (φ γ') := by
    apply (GeneralLinear.reindex (R := L) (finCongr h)).symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact hφ γ'
  have hDisc : weylDiscriminant (restrictionEmbedding b (n + 1) γ') =
      Algebra.norm L (weylDiscriminant γ') := by
    rw [hρ, discriminant_reindex_finCongr]
    change weylDiscriminant (Matrix.GeneralLinearGroup.map e.symm.toRingHom γ') = _
    rw [← map_weylDiscriminant]
    exact (heN (e.symm (weylDiscriminant γ'))).symm.trans
      (congrArg (Algebra.norm L) (e.apply_symm_apply (weylDiscriminant γ')))
  have hDisc₀ : weylDiscriminant γ' ≠ 0 := by
    have h := det_ordinaryWeylDifferential γ' hreg
    exact h.2 ▸ h.1.ne_zero
  have hpos : 0 < LocalField.residueNormalizedAbsoluteValue L
      (Algebra.norm L (weylDiscriminant γ')) :=
    (LocalField.residueNormalizedAbsoluteValue L).pos_iff.mpr (Algebra.norm_ne_zero_iff.mpr hDisc₀)
  have h₁ : inductionTransferFactorOne b γ' = 1 := by
    unfold inductionTransferFactorOne
    rw [hDisc, div_self (Real.sqrt_pos.2 hpos).ne']
  have h₂ : inductionTransferFactorTwo (1 : Lˣ →* Circle) σ 1 e₀ γ' = 1 := by
    have hProd : cyclicResultantProduct σ 1 γ' = 1 := by simp [cyclicResultantProduct]
    have hLift : ∃ a : Lˣ, algebraMap L M (a : L) = e₀ * cyclicResultantProduct σ 1 γ' := by
      refine ⟨Units.mk0 (e.symm e₀) ((map_ne_zero _).mpr he₀), ?_⟩
      rw [hProd, mul_one, Units.val_mk0, ← he, e.apply_symm_apply]
    rw [inductionTransferFactorTwo, dite_eq_left hLift, MonoidHom.one_apply, Circle.coe_one]
  rw [inductionTransferFactor, h₁, h₂, Complex.ofReal_one, one_mul, one_mul, hCoeff]

end Langlands.BaseChange
