import Langlands.AllField.Representation.RankinSelberg.TwoBlockJacquetConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductInputStatements
import Langlands.Covering.KazhdanPatterson.CoverQuasicuspidalUnitarization
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Covering.KazhdanPatterson.EqualBlockCuspidalJacquet
import Langlands.Covering.KazhdanPatterson.EqualBlockProductNonScalarJacquet
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductProof
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Representation.CentralDefectLengthTwo

/-! # Irreducibility of the square of a genuine quasicuspidal representation -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Shahidi ClosedSemidirect Aubert.General Representation
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

set_option maxHeartbeats 1500000 in
/-- The non-scalar Jacquet action in one realization, combined with the covered
cuspidal geometric lemma, proves square irreducibility for every realization. -/
theorem kpCuspidalSquareIrreducibility : KPCuspidalSquareIrreducibilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r hr ρ hρi hρQ
  cases r with
  | zero => exact (Nat.not_lt_zero _ hr).elim
  | succ r =>
    intro B m ω τ hτ
    let σ := G (r.succ + r.succ)
    let D' := D (r.succ + r.succ)
    let η := G r.succ
    let D₀ := D r.succ
    let : TopologicalSpace η.Extension := D₀.topology
    let : TopologicalSpace σ.Extension := D'.topology
    let : IsTopologicalGroup σ.Extension := D'.isTopologicalGroup
    let : LocallyCompactSpace (GeneralLinear (r.succ + r.succ) F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F _
    let : LocallyCompactSpace σ.Extension := D'.locallyCompactSpace
    let : NonarchimedeanGroup (GeneralLinear (r.succ + r.succ) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F _
    let : NonarchimedeanGroup σ.Extension := D'.nonarchimedeanGroup
    obtain ⟨s, ⟨b⟩⟩ :=
      exists_isUnitarizable_kpRealPowerTwist_of_isKPQuasicuspidal η D₀ hn hr ε ρ hρi hρQ
    let χ := kpRealPowerCharacter (projection η) s
    let hχ := isOpen_ker_kpRealPowerCharacter (projection η) D₀.continuous_projection s
    let π := (kpRealPowerTwist (inl η) (projection η) D₀.continuous_projection
      (projection_inl η) ε s).obj ρ
    have hπi : π.obj.IsIrreducible := (SmoothRep.isIrreducible_twist_iff χ hχ ρ.obj).mpr hρi
    have hπQ : IsKPQuasicuspidal η D₀ hn π.obj.representation :=
      (isKPQuasicuspidal_realPowerTwist_iff η D₀ hn s ρ.obj.representation).mpr hρQ
    have hπa := isAdmissible_of_isKPQuasicuspidal_via_compactCoefficients η D₀ hn hr π.obj hπi hπQ
    have hϖ := AllField.RankinSelberg.TwoBlockConvergence.uniformizerUnit_isUniformizingElement F
    obtain ⟨ω₀, τ₀, hτ₀, hτ₀a, ⟨b₀⟩, z, c₀, hz, hnon⟩ :=
      exists_kpEqualBlockProduct_nonscalarJacquet σ D' hn hA K H c m D ε π hϖ hπa hπi b
    let T := kpParabolicTriple σ D' hn B
    let d := T.isSemidirectDecomposition
    let θ := trivialRadicalCharacter T
    let I₀ := θ.normalizedInductionFunctor.obj τ₀.obj
    let J₀ := θ.normalizedLocalizationFunctor.obj I₀
    have hτ₀Q : IsKPLeviQuasicuspidal σ D' hn B τ₀.obj.representation :=
      kpMetaplecticTensor_quasicuspidal (hτ := hτ₀) (hFactors := fun i => by
        fin_cases i <;> exact hπQ)
    obtain ⟨hlen, _⟩ := kpEqualBlockCuspidalJacquet_length_and_subquotient σ D' hn hr
      kpLeviCuspidalGeometricLemma
      τ₀.obj hτ₀.1 hτ₀Q
    have hU := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
      (isLimitOfCompactSubgroups_kpRadical σ D' hn B)
    have hp : Continuous d.projection := by
      rw [T.isSemidirectDecomposition_projection d]
      exact continuous_kpParabolicTriple_projection σ D' hn B
    have hcof : CompactOpenCofinal σ.Extension := by
      intro J
      obtain ⟨L, hL, hLJ⟩ := compactOpenSubgroupBasis σ.Extension (J : Set σ.Extension) J.mem_nhds_one
      exact ⟨L, hL, fun _ hx => hLJ hx⟩
    let I₁ := (normalizedInductionFunctor d T.closed_U).obj τ₀.obj
    let J₁ := (jacquetFunctor d T.closed_U).obj I₁
    let e : I₀ ≅ I₁ := θ.normalizedInductionIso d rfl hU τ₀.obj
    let ej : J₀ ≅ J₁ := θ.normalizedLocalizationFunctor.mapIso e
    have hlen₁ : repLength J₁.representation ≤ 2 := by
      rw [← repLength_congr (SmoothRep.equivOfIso ej)]
      exact hlen
    have hnon₁ : ∃ q : J₁, J₁.representation z.val q ≠ c₀ • q := by
      obtain ⟨q, hq⟩ := hnon
      let f := SmoothRep.hom ej.hom
      refine ⟨f q, fun he => hq ((SmoothRep.equivOfIso ej).toLinearEquiv.injective ?_)⟩
      change f (J₀.representation z.val q) = f (c₀ • q)
      exact (Representation.IntertwiningMap.isIntertwining _ _ f z.val q).trans
        (he.trans (map_smul f c₀ q).symm)
    have hI₀a : I₀.IsAdmissible := isAdmissible_kpNormalizedInduction σ D' hn B ε τ₀ hτ₀a
    have hI₀u : IsUnitarizable I₀.representation := ⟨kpNormalizedInductionPositiveForm σ D' hn B ε τ₀ b₀⟩
    have hI₁a : I₁.IsAdmissible := isAdmissible_of_injective (SmoothRep.hom e.inv)
      (SmoothRep.equivOfIso e.symm).toLinearEquiv.injective hI₀a
    have hI₁u : IsUnitarizable I₁.representation :=
      (isUnitarizable_iff_of_equiv (SmoothRep.equivOfIso e)).mp hI₀u
    have hI₁i : I₁.IsIrreducible := isIrreducible_of_nonscalar_jacquet_and_repLength_le_two
      d T.closed_U hU τ₀.obj hp hcof hτ₀.1 hτ₀a z c₀ hz hI₁a hI₁u hlen₁ hnon₁
    have hI₀i : ((kpNormalizedInduction σ D' hn ε B).obj τ₀).obj.IsIrreducible :=
      SmoothRep.isIrreducible_of_iso e.symm hI₁i
    let τs := (coveredLeviBlockRealPowerTwist B σ D' ε (fun _ => s)).obj τ
    let ωs := (coveredLeviBlockRealPowerCharacter B σ (fun _ => s)).comp
      (Subgroup.inclusion (center_le_leviPreimage B σ)) * ω
    let factors := twoBlocksFamily (T := fun t => letI := (D t).topology;
      GenuineSmoothRep.{u, u, u} (inl (G t)) ε) hr hr π π
    let ρs := twoBlocksFamily (T := fun t => letI := (D t).topology;
      GenuineSmoothRep.{u, u, u} (inl (G t)) ε) hr hr ρ ρ
    have ht : kpBlockRealPowerTwist B ε (fun i => K (B.size i)) H c
        (fun i => D (B.size i)) ρs (fun _ => s) = factors := by
      funext i
      fin_cases i <;> rfl
    have hτs := IsGenuineMetaplecticTensorProduct.blockRealPowerTwist B σ D' ε n hn
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) Nat.zero_lt_two ρs (fun _ => s) ω τ hτ
    rw [ht] at hτs
    have hIₛi := (kpProduct_irreducibility_independent kpMetaplecticTensorProduct hζ hn hA H hH c hc ψ hψ
      D ε B Nat.zero_lt_two (by omega) m m factors (fun i => by fin_cases i <;> exact hπi)
      ω₀ ωs τ₀ τs hτ₀ hτs).mp hI₀i
    exact (kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff σ D' hn B ε s τ).mp hIₛi

end Langlands.KazhdanPatterson
