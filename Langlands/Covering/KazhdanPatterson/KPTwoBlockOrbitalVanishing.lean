import Langlands.Covering.KazhdanPatterson.KPNonellipticWindow
import Langlands.Covering.KazhdanPatterson.KPRefinedRadicalProduct
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.BaseChange.TwoBlockConstantTermOrbitalVanishing
import Langlands.Representation.Aubert.General.AlternatingOperator

/-! # Vanishing of nonelliptic orbital integrals from covered two-block constant terms -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear BaseChange JacquetLanglands MeasureTheory QuotientIntegration TraceFormula
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open scoped Pointwise

attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection G)) (hn : (n : F) ≠ 0)

local notation "E" => G.Extension
local notation "p" => projection G

/-- The integrals over every two-sided translate of each standard two-block
lifted radical vanish for all Haar measures. -/
def HasZeroKPTwoBlockConstantTerms (f : E → ℂ) : Prop :=
  letI := D.topology
  ∀ B : BlockShape r, B.length = 2 →
    let U := (kpParabolicTriple G D hn B).U
    letI : MeasurableSpace E := borel E
    ∀ (μU : Measure U) [μU.IsHaarMeasure] (x y : E),
      (∫ u : U, f (x * u.val * y) ∂μU) = 0

/-- Transport the linear commutator change of variables through the radical splitting. -/
theorem integral_kpRadical_conj_eq_zero {B : BlockShape r} (hB : B.length = 2)
    (m : B.Levi F) (hm : Pairwise fun i j => IsCoprime (m i).val.charpoly (m j).val.charpoly)
    (δ : E) (hδ : p δ = B.leviEmbedding F m) (f : E → ℂ)
    (hcusp : HasZeroKPTwoBlockConstantTerms G D hn f) :
    letI := D.topology
    let U := (kpParabolicTriple G D hn B).U
    letI : MeasurableSpace E := borel E
    ∀ (μU : Measure U) [μU.IsHaarMeasure] (x : E),
      (∫ u : U, f (x⁻¹ * (u.val⁻¹ * δ * u.val) * x) ∂μU) = 0 := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  intro U
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro μU _ x
  let e := kpRadicalLinearEquiv hn B G D
  let Ψ : U ≃ₜ* U := (e.trans (BlockShape.twistContinuousMulEquiv hB m hm)).trans e.symm
  have hM : δ ∈ (kpParabolicTriple G D hn B).M := ⟨m, hδ.symm⟩
  have he (u : U) : δ⁻¹ * u.val⁻¹ * δ * u.val = (Ψ u).val := by
    have hmem : δ⁻¹ * u.val⁻¹ * δ ∈ U := by
      have hN := (kpParabolicTriple G D hn B).normalizes
        ((kpParabolicTriple G D hn B).M.inv_mem hM)
      simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp hN u.val⁻¹).mp
        (U.inv_mem u.property)
    suffices h : (⟨_, U.mul_mem hmem u.property⟩ : U) = Ψ u from congrArg Subtype.val h
    apply e.injective
    change _ = e (e.symm (BlockShape.twistContinuousMulEquiv hB m hm (e u)))
    rw [e.apply_symm_apply]
    apply Subtype.ext
    change p (δ⁻¹ * u.val⁻¹ * δ * u.val) = (BlockShape.twistHom hB m (e u)).val
    rw [BlockShape.twistHom_apply_coe, map_mul, map_mul, map_mul, map_inv, map_inv, hδ]
    rfl
  have he' (u : U) : x⁻¹ * (u.val⁻¹ * δ * u.val) * x = x⁻¹ * δ * (Ψ u).val * x := by
    rw [← he]
    group
  simp_rw [he']
  refine (integral_map_equiv Ψ.toHomeomorph.toMeasurableEquiv
    (fun v : U => f (x⁻¹ * δ * v.val * x))).symm.trans ?_
  have : (μU.map Ψ).IsHaarMeasure := Ψ.isHaarMeasure_map μU
  exact hcusp B hB (μU.map Ψ) (x⁻¹ * δ) x

/-- The two-block constant term criterion for a locally split finite central cover. -/
theorem hasZeroKPNonellipticOrbits_of_twoBlock (hr : 0 < r) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    ∀ (μ : Measure E) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (f : E → ℂ),
      Measurable f → HasZeroKPTwoBlockConstantTerms G D hn f → HasZeroKPNonellipticOrbits G μ f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_nonarchimedean F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.nonarchimedeanGroup
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology G D
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro μ _ _ f hf hcusp γ hreg _ hell C η _ _ ν hν
  let θ := MonoidHom.id E
  by_cases hInt : Integrable (twistedOrbitFunction θ γ f) ν
  · obtain ⟨K, hK, -⟩ := Aubert.General.compactOpenCofinal_of_nonarchimedean E ⊤
    obtain ⟨k, hk, hkr, a, m, ha, -, -, hm⟩ :=
      exists_twoBlock_of_regularSemisimple_of_not_regularElliptic hr (p γ) hreg hell
    obtain ⟨g, hg⟩ := projection_surjective G a
    let B := ProductLeviChamber.twoBlock r k hk hkr
    let T := kpParabolicTriple G D hn B
    let δ := twistedConj θ g γ
    have hδ : p δ = B.leviEmbedding F m := by
      change p (g⁻¹ * γ * g) = _
      rw [map_mul, map_mul, map_inv, hg]
      exact ha
    let η' := Measure.map (twistedCentralizerConj θ γ g) η
    have : η'.IsMulRightInvariant :=
      isMulRightInvariant_map_continuousMulEquiv (twistedCentralizerConj θ γ g) η
    have : η'.IsHaarMeasure := (twistedCentralizerConj θ γ g).isHaarMeasure_map η
    have hν' := isCompatible_map_twistedConj θ γ g η η' μ rfl ν hν
    obtain ⟨hInt', heq⟩ := twistedOrbitalIntegral_map_conj θ γ g ν f
    change twistedOrbitalIntegral θ γ ν f = 0
    rw [← heq]
    have := T.closed_U.locallyCompactSpace
    let μU : Measure T.U := Measure.haar
    have : μU.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
    let e := kpRadicalLinearEquiv hn B G D
    have : μU.IsMulRightInvariant := by
      constructor
      intro u
      have hmul : (· * u) = (u * ·) := by
        funext v
        apply e.injective
        rw [map_mul, map_mul]
        exact Subtype.ext (B.mul_comm_of_mem_unipotentSubgroup rfl (e v).property (e u).property)
      rw [hmul, map_mul_left_eq_self]
    have hp (t : E) (ht : t ∈ twistedCentralizer θ δ) : p t ∈ glCentralizer (B.leviEmbedding F m) := by
      change t⁻¹ * δ * t = δ at ht
      change (p t)⁻¹ * B.leviEmbedding F m * p t = B.leviEmbedding F m
      rw [← hδ, ← map_inv, ← map_mul, ← map_mul, ht]
    refine twistedOrbitalIntegral_eq_zero_of_integrable_unipotent θ continuous_id δ
      μ η' _ hν' K hK T.U T.closed_U μU ?_ ?_ hf (hInt'.mpr hInt) ?_
    · intro t ht u hu
      have htM : t ∈ T.M := glCentralizer_le_leviSubgroup B m hm (hp t ht)
      exact (Subgroup.mem_normalizer_iff.mp (T.normalizes htM) u).mp hu
    · intro S hS
      obtain ⟨L, hL, hsub⟩ := exists_isCompact_glCentralizer_mem_unipotent_mul B m hm
        (p '' S) (hS.image D.continuous_projection)
      refine ⟨p ⁻¹' L, (isProperMap_projection G D hn).isCompact_preimage hL, ?_⟩
      intro t ht hts
      apply hsub _ (hp t ht)
      obtain ⟨u, hu, s, hs, rfl⟩ := Set.mem_mul.mp hts
      exact Set.mem_mul.mpr ⟨p u, (e ⟨u, hu⟩).property, p s, ⟨s, hs, rfl⟩, (map_mul p u s).symm⟩
    · exact integral_kpRadical_conj_eq_zero G D hn (B := B) rfl m hm δ hδ f hcusp μU
  · exact integral_undef hInt

end Langlands.KazhdanPatterson
