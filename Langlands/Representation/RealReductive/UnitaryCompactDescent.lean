import Langlands.Analysis.CompactLinearParameterIntegralProof
import Langlands.Analysis.Local.QuotientCompactDescent
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Representation.RealReductive.UnitaryClusterCompactness

/-! # Compact descent for diagonal unitary orbital integrals -/

open Function Langlands.QuotientIntegration Langlands.Shimura Langlands.TraceFormula
open Matrix (diagonal)
open MeasureTheory MeasureTheory.Measure Set Topology
open scoped CompactlySupported ContDiff Matrix.Norms.Elementwise

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Z" γ:max => (pointCentralizer ι n p γ)
local notation "R" z:max γ:max => (Subgroup.subgroupOf (Z γ) (Z z))

omit [Fintype ι] in
private theorem unitaryMatrices_mul (x y : G) :
    unitaryMatrices ι n p (x * y) = unitaryMatrices ι n p x * unitaryMatrices ι n p y := rfl

private theorem unitaryCentralizer_le_of_separated_diagonal {z γ : G} {a d : ι → Fin n → ℂ}
    (ha : ∀ i, unitaryMatrices ι n p z i = diagonal (a i))
    (hd : ∀ i, unitaryMatrices ι n p γ i = diagonal (d i))
    (hsep : ∀ i k l, a i k ≠ a i l → d i k ≠ d i l) : Z γ ≤ Z z := by
  intro x hx
  change x ∈ twistedCentralizer (MonoidHom.id G) γ at hx
  change x ∈ twistedCentralizer (MonoidHom.id G) z
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  apply isClosedEmbedding_unitaryMatrices.injective
  funext i
  have he := congrArg (fun y : G => unitaryMatrices ι n p y i) hx
  simp only [unitaryMatrices_mul, Pi.mul_apply, hd] at he
  simp only [unitaryMatrices_mul, Pi.mul_apply, ha]
  exact mul_diagonal_eq_diagonal_mul_iff.mpr fun k l hkl =>
    mul_diagonal_eq_diagonal_mul_iff.mp he k l (hsep i k l hkl)

/-- Orbital integrand on the relative quotient inside the reference centralizer. -/
def relativeUnitaryOrbitalFunction (z γ : G) (f : G → ℂ) : LeftQuotient (R z γ) → ℂ :=
  twistedOrbitFunction (MonoidHom.id G) γ f ∘ relativeLeftQuotientMap (Z γ) (Z z) 1

omit [Fintype ι] in
private theorem relativeUnitaryOrbitalFunction_mk (z γ : G) (f : G → ℂ) (h : Z z) :
    relativeUnitaryOrbitalFunction z γ f (leftQuotientMap (R z γ) h) =
      f (h.val⁻¹ * γ * h.val) := by
  simp only [relativeUnitaryOrbitalFunction, Function.comp_apply,
    relativeLeftQuotientMap_mk, mul_one]
  rfl

/-- With a fixed compact weight, average conjugates of a unitary test function. -/
def unitaryCompactConjugationAverage (μ : Measure G) (b : C_c(G, ℝ)) (f : G → ℂ) :
    G → ℂ :=
  fun y => ∫ g, b g • f (g⁻¹ * y * g) ∂μ

private def unitaryConjugationLinear (g : G) : A →L[ℝ] A :=
  let l := unitaryMatrices ι n p g⁻¹
  let r := unitaryMatrices ι n p g
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => l * Y * r
      map_add' := fun X Y => by rw [mul_add, add_mul]
      map_smul' := fun a X => by simp }

private theorem continuous_unitaryConjugationLinear :
    Continuous (unitaryConjugationLinear (ι := ι) (n := n) (p := p)) := by
  have h : Continuous (unitaryMatrices ι n p) := isClosedEmbedding_unitaryMatrices.continuous
  apply continuous_clm_apply.mpr
  intro Y
  change Continuous (fun g : G => unitaryMatrices ι n p g⁻¹ * Y * unitaryMatrices ι n p g)
  exact ((h.comp continuous_inv).mul continuous_const).mul h

/-- Compact conjugation averaging preserves the matrix-entry test functions. -/
theorem isTestFunction_unitaryCompactConjugationAverage [DecidableEq ι]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] (b : C_c(G, ℝ)) {f : G → ℂ}
    (hf : IsTestFunction ι n p f) :
    IsTestFunction ι n p (unitaryCompactConjugationAverage μ b f) := by
  let W := unitaryCompactConjugationAverage μ b f
  refine ⟨?_, ?_⟩
  · let K := (fun x : G × G => x.1 * x.2 * x.1⁻¹) '' (tsupport b ×ˢ tsupport f)
    have hK : IsCompact K := (b.hasCompactSupport.prod hf.1).image
      ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro y hy
    by_contra hyK
    apply hy
    change (∫ g, b g • f (g⁻¹ * y * g) ∂μ) = 0
    apply integral_eq_zero_of_ae
    refine Filter.Eventually.of_forall fun g => ?_
    change b g • f (g⁻¹ * y * g) = 0
    by_cases hg : g ∈ tsupport b
    · have hnot : g⁻¹ * y * g ∉ tsupport f := by
        intro h
        exact hyK ⟨(g, g⁻¹ * y * g), ⟨hg, h⟩, by dsimp; group⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]
  · obtain ⟨_, F, hF, hfF⟩ := hf
    let bC (g : G) : ℂ := b g
    have hbC : Continuous bC := Complex.continuous_ofReal.comp b.continuous
    have h := (Langlands.Analysis.compactLinearParameterIntegral G A A μ
      (tsupport b) b.hasCompactSupport univ isOpen_univ univ isOpen_univ
      bC hbC unitaryConjugationLinear continuous_unitaryConjugationLinear
      F hF.contDiffOn (fun _ _ _ _ => mem_univ _)).1
    refine ⟨_, contDiffOn_univ.mp h, fun y => ?_⟩
    change W y = ∫ g in tsupport b, bC g * F (unitaryConjugationLinear g
      (unitaryMatrices ι n p y)) ∂μ
    simp only [W, unitaryCompactConjugationAverage, hfF, unitaryMatrices_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport b)]
    · apply setIntegral_congr_fun b.hasCompactSupport.measurableSet
      intro g _
      rfl
    · intro g hg
      rw [image_eq_zero_of_notMem_tsupport hg, zero_smul]

private theorem unitaryCompactConjugationAverage_at_reference
    {μ : Measure G} {z : G} {c : ℝ} (Mz : OrbitMeasures ι n p μ z c)
    {f : G → ℂ} (hf : Continuous f) (b : C_c(G, ℝ))
    {K : Set (LeftQuotient (Z z))}
    (hb : ∀ g, leftQuotientMap (Z z) g ∈ K →
      (∫ h : Z z, b (h.val * g) ∂Mz.centralizer) = 1)
    (hK : ∀ g, f (g⁻¹ * z * g) ≠ 0 → leftQuotientMap (Z z) g ∈ K) :
    unitaryCompactConjugationAverage μ b f z = orbitalIntegral z Mz.quotient f := by
  let w (g : G) := b g • f (g⁻¹ * z * g)
  let : Mz.centralizer.IsMulRightInvariant := Mz.rightInvariant
  have hw : Continuous w := b.continuous.smul
    (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  have hws : HasCompactSupport w := b.hasCompactSupport.smul_right
  change (∫ g, w g ∂μ) = ∫ q, twistedOrbitFunction (MonoidHom.id G) z f q ∂Mz.quotient
  rw [← Mz.compatible.integral_formula w hw hws]
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h g =>
    rw [quotientAverage_mk, twistedOrbitFunction_mk, MonoidHom.id_apply]
    have hleft (h : Z z) : (h.val * g)⁻¹ * z * (h.val * g) = g⁻¹ * z * g :=
      twistedConj_left_mul (MonoidHom.id G) z h g
    simp only [w, hleft, integral_smul_const]
    by_cases hz : f (g⁻¹ * z * g) = 0
    · rw [hz, smul_zero]
    · rw [hb g (hK g hz), one_smul]

omit [Fintype ι] in
private theorem isClosed_unitaryCentralizer (γ : G) : IsClosed (Z γ : Set G) := by
  change IsClosed (twistedCentralizer (MonoidHom.id G) γ : Set G)
  rw [twistedCentralizer_id]
  exact Set.isClosed_centralizer _

private theorem regular_unitaryDescentHaar {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [IsHaarMeasure μ] : μ.Regular := by
  let K := Classical.choice (inferInstance : Nonempty (TopologicalSpace.PositiveCompacts L))
  exact regular_of_isMulLeftInvariant K.isCompact K.interior_nonempty K.isCompact.measure_lt_top.ne

set_option maxHeartbeats 1600000 in
private theorem unitaryCompactDescent_of_weight [LocallyCompactSpace G] [SecondCountableTopology G]
    {μ : Measure G} [IsHaarMeasure μ] {z γ : G} {c₀ c : ℝ}
    (Mz : OrbitMeasures ι n p μ z c₀) (M : OrbitMeasures ι n p μ γ c)
    {d : ι → Fin n → ℂ} (hγ : ∀ i, unitaryMatrices ι n p γ i = diagonal (d i))
    (hle : Z γ ≤ Z z) (b : C_c(G, ℝ)) {f : G → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f)
    (K : Set (LeftQuotient (Z z)))
    (hbK : ∀ g, leftQuotientMap (Z z) g ∈ K →
      (∫ h : Z z, b (h.val * g) ∂Mz.centralizer) = 1)
    (hsupp : ∀ g, f (g⁻¹ * γ * g) ≠ 0 → leftQuotientMap (Z z) g ∈ K) :
    letI : MeasurableSpace (R z γ) := borel _
    letI : BorelSpace (R z γ) := ⟨rfl⟩
    letI : MeasurableSpace (LeftQuotient (R z γ)) := borel _
    letI : BorelSpace (LeftQuotient (R z γ)) := ⟨rfl⟩
    ∃ (η : Measure (R z γ)) (ν : Measure (LeftQuotient (R z γ))),
      η.IsHaarMeasure ∧ ∃ hr : η.IsMulRightInvariant,
      letI := hr
      Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle) η =
        M.centralizer ∧
      IsCompatible (R z γ) Mz.centralizer η ν ∧
      orbitalIntegral γ M.quotient f = ∫ q, relativeUnitaryOrbitalFunction z γ
        (unitaryCompactConjugationAverage μ b f) q ∂ν := by
  let : Mz.centralizer.IsHaarMeasure := Mz.haar
  let : Mz.centralizer.IsMulRightInvariant := Mz.rightInvariant
  let hH : IsClosed (Z z : Set G) := isClosed_unitaryCentralizer z
  let : LocallyCompactSpace (Z z) := hH.locallyCompactSpace
  let : SecondCountableTopology (Z z) := TopologicalSpace.Subtype.secondCountableTopology _
  let : Mz.centralizer.Regular := regular_unitaryDescentHaar Mz.centralizer
  let W := unitaryCompactConjugationAverage μ b f
  let J := R z γ
  let : MeasurableSpace J := borel _
  let : BorelSpace J := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let hZ : IsClosed (Z γ : Set G) := isClosed_unitaryCentralizer γ
  let hJ : IsClosed (J : Set (Z z)) := hZ.preimage continuous_subtype_val
  let : LocallyCompactSpace J := hJ.locallyCompactSpace
  let : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology _
  let : M.centralizer.IsHaarMeasure := M.haar
  let : M.centralizer.IsMulRightInvariant := M.rightInvariant
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle
  let η := M.centralizer.map e.symm
  let heHaar : η.IsHaarMeasure := e.symm.isHaarMeasure_map M.centralizer
  let heRight : η.IsMulRightInvariant := isMulRightInvariant_map e.symm M.centralizer
  let : η.IsHaarMeasure := heHaar
  let : η.IsMulRightInvariant := heRight
  let : η.Regular := regular_unitaryDescentHaar η
  have hη : η.map e = M.centralizer := e.toHomeomorph.toMeasurableEquiv.map_map_symm
  obtain ⟨ν, hν⟩ := compatibleMeasureExists J hJ Mz.centralizer η
  refine ⟨η, ν, heHaar, heRight, hη, hν, ?_⟩
  let j := twistedOrbitFunction (MonoidHom.id G) γ id
  have hj : IsClosedEmbedding j := isClosedEmbedding_unitary_diagonal_orbit hγ
  let F' : C_c(LeftQuotient (Z γ), ℂ) :=
    ⟨⟨f ∘ j, hfc.comp hj.continuous⟩, hfs.comp_isClosedEmbedding hj⟩
  have hF' : support F' ⊆ leftQuotientProjection hle ⁻¹' K := by
    intro q hq
    induction q using Quotient.inductionOn with
    | h g =>
      change f (g⁻¹ * γ * g) ≠ 0 at hq
      exact hsupp g hq
  have hIntegral := quotientCompactDescent (μG := μ) hle hZ hH hη M.compatible
    Mz.compatible hν K b hbK F' hF'
  have hL : orbitalIntegral γ M.quotient f = ∫ q, F' q ∂M.quotient := by
    apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h g => rfl
  refine hL.trans (hIntegral.trans ?_)
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h h =>
    change (∫ g, b g • F' (relativeLeftQuotientMap (Z γ) (Z z) g
      (leftQuotientMap J h)) ∂μ) = relativeUnitaryOrbitalFunction z γ W (leftQuotientMap J h)
    rw [relativeUnitaryOrbitalFunction_mk]
    change (∫ g, b g • f ((h.val * g)⁻¹ * γ * (h.val * g)) ∂μ) =
      ∫ g, b g • f (g⁻¹ * (h.val⁻¹ * γ * h.val) * g) ∂μ
    simp only [mul_inv_rev, mul_assoc]

/-- A compact weight transfers a separated diagonal family of orbital integrals
to the reference centralizer and gives the reference orbital integral at `z`. -/
theorem exists_unitaryCompactDescent [DecidableEq ι]
    {μ : Measure G} [IsHaarMeasure μ] {z : G} {a : ι → Fin n → ℂ}
    (ha : ∀ i, unitaryMatrices ι n p z i = diagonal (a i))
    {T : Set (ι → Fin n → ℂ)} (hT : IsCompact T) (haT : a ∈ T)
    (hsep : ∀ d ∈ T, ∀ i k l, a i k ≠ a i l → d i k ≠ d i l)
    {c₀ : ℝ} (Mz : OrbitMeasures ι n p μ z c₀)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ∃ b : C_c(G, ℝ), (∀ g, 0 ≤ b g) ∧
      let W := unitaryCompactConjugationAverage μ b f
      IsTestFunction ι n p W ∧ W z = orbitalIntegral z Mz.quotient f ∧
      ∀ d ∈ T, ∀ γ : G, (∀ i, unitaryMatrices ι n p γ i = diagonal (d i)) →
      ∀ (c : ℝ) (M : OrbitMeasures ι n p μ γ c),
        ∃ hle : Z γ ≤ Z z,
          letI : MeasurableSpace (R z γ) := borel _
          letI : BorelSpace (R z γ) := ⟨rfl⟩
          letI : MeasurableSpace (LeftQuotient (R z γ)) := borel _
          letI : BorelSpace (LeftQuotient (R z γ)) := ⟨rfl⟩
          ∃ (η : Measure (R z γ)) (ν : Measure (LeftQuotient (R z γ))),
            η.IsHaarMeasure ∧ ∃ hr : η.IsMulRightInvariant,
            letI := hr
            Measure.map (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle) η =
              M.centralizer ∧
            IsCompatible (R z γ) Mz.centralizer η ν ∧
            orbitalIntegral γ M.quotient f = ∫ q, relativeUnitaryOrbitalFunction z γ W q ∂ν := by
  let : LocallyCompactSpace A := inferInstanceAs (LocallyCompactSpace (ι → Fin n → Fin n → ℂ))
  let : SecondCountableTopology A :=
    inferInstanceAs (SecondCountableTopology (ι → Fin n → Fin n → ℂ))
  have hmat : IsClosedEmbedding (unitaryMatrices ι n p) := isClosedEmbedding_unitaryMatrices
  let : LocallyCompactSpace G := hmat.locallyCompactSpace
  let : SecondCountableTopology G := hmat.isEmbedding.secondCountableTopology
  let : Mz.centralizer.IsHaarMeasure := Mz.haar
  let : Mz.centralizer.IsMulRightInvariant := Mz.rightInvariant
  let hH : IsClosed (Z z : Set G) := isClosed_unitaryCentralizer z
  let : LocallyCompactSpace (Z z) := hH.locallyCompactSpace
  let : SecondCountableTopology (Z z) := TopologicalSpace.Subtype.secondCountableTopology _
  let : Mz.centralizer.Regular := regular_unitaryDescentHaar Mz.centralizer
  have hfc : Continuous f := by
    obtain ⟨_, F, hF, hfF⟩ := hf
    rw [show f = F ∘ unitaryMatrices ι n p from funext hfF]
    exact hF.continuous.comp hmat.continuous
  obtain ⟨K, hK, hsupp⟩ := exists_compact_unitary_cluster_conjugators ha hT hsep hf.1
  obtain ⟨b, hb, hbK⟩ := realQuotientCompactNormalization (Z z) hH Mz.centralizer K hK
  let W := unitaryCompactConjugationAverage μ b f
  have hWz : W z = orbitalIntegral z Mz.quotient f :=
    unitaryCompactConjugationAverage_at_reference Mz hfc b hbK
      (fun g hg => hsupp a haT z ha g (subset_tsupport _ hg))
  refine ⟨b, hb, isTestFunction_unitaryCompactConjugationAverage b hf, hWz, ?_⟩
  intro d hd γ hγ c M
  refine ⟨unitaryCentralizer_le_of_separated_diagonal ha hγ (hsep d hd), ?_⟩
  exact unitaryCompactDescent_of_weight Mz M hγ _ b hfc hf.1 K hbK
    (fun g hg => hsupp d hd γ hγ g (subset_tsupport _ hg))

end

end Langlands.RealReductive
