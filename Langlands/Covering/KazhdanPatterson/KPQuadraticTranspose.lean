import Langlands.Covering.KazhdanPatterson.KPQuadraticCutoff
import Langlands.Covering.KazhdanPatterson.KPQuadraticGaussRank
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameMatrix
import Langlands.Covering.KazhdanPatterson.KPTorusFunctionalCoordinates

noncomputable section

namespace Langlands.KazhdanPatterson.Quadratic

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {σ : CentralTwoCocycle (GeneralLinear (1 + 1) F) (rootsOfUnity 2 F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity 2 F)}
  (hn : ((2 : ℕ) : F) ≠ 0)

local notation "U" => kpWhittakerSubgroup σ D hn
local notation "i₀" => (0 : Fin 1)

private theorem root_cutoff :
    letI := D.topology
    ∀ B : OpenSubgroup U, IsCompact (B : Set U) → ∃ A : Set F, IsCompact A ∧
      ∀ S : AddSubgroup F, IsCompact (S : Set F) → IsOpen (S : Set F) → A ⊆ S →
        ∃ K : OpenSubgroup U, B ≤ K ∧ IsCompact (K : Set U) ∧
          kpSimpleRootPreimage σ D hn (Fin.rev i₀) K.toSubgroup = S := by
  let : TopologicalSpace σ.Extension := D.topology
  intro B hB
  let e : U →* Multiplicative F := GeneralLinear.UpperUnipotent.superdiagonalSum.comp
    (kpWhittakerProjection σ D hn)
  let E (u : U) := (e u).toAdd
  have he : Continuous E := continuous_toAdd.comp
    (GeneralLinear.UpperUnipotent.superdiagonalSumContinuous.continuous.comp
      (continuous_kpWhittakerProjection σ D hn))
  let r := kpWhittakerSimpleRoot σ D hn (Fin.rev i₀)
  have hr (a : F) : E (r a) = a := superdiagonalSum_kpWhittakerSimpleRoot σ D hn (Fin.rev i₀) a
  refine ⟨_, hB.image he, fun S hc ho hs => ?_⟩
  obtain ⟨L, hL, hsub⟩ := kpWhittakerSubgroup_compactContainment σ D hn _
    (hB.union (hc.image (continuous_kpWhittakerSimpleRoot σ D hn (Fin.rev i₀))))
  let K : OpenSubgroup U := ⟨L.toSubgroup ⊓ S.toSubgroup.comap e, L.isOpen.inter (ho.preimage he)⟩
  refine ⟨K, fun x hx => ⟨hsub (Or.inl hx), hs ⟨x, hx, rfl⟩⟩,
    hL.inter_right (hc.isClosed.preimage he), ?_⟩
  ext a
  change (r a ∈ L ∧ E (r a) ∈ S) ↔ a ∈ S
  rw [hr]
  exact and_iff_right_of_imp fun h => hsub (Or.inr ⟨a, h, rfl⟩)

set_option maxHeartbeats 2400000 in
theorem transpose_factor [CharZero F] (hζ : (primitiveRoots 2 F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity 2 F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (hA : ∀ a : rootsOfUnity 2 F, a ^ 2 = 1)
    (hσ : ∀ t v : Fin (1 + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    (ψ : UnitaryAdditiveCharacter F) {g : σ.Extension}
    (hg : projection σ g = permutation (1 + 1) F (simpleSwap i₀))
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj] :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (1 + 1) F) := LocalFieldTopology.generalLinear_nonarchimedean F (1 + 1)
    letI : T2Space (GeneralLinear (1 + 1) F) := LocalFieldTopology.generalLinear_t2Space F (1 + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [IsMulLeftInvariant μ]
      [IsMulRightInvariant μ] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      ∃ M : Module.End ℂ P.torusRepresentation.obj.obj, Module.finrank ℂ (LinearMap.range M) ≤ 1 ∧
        ∀ b, ∃ ℓ : Module.Dual ℂ P.torusRepresentation.obj.obj, ∀ v,
          kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b) v = ℓ (M v) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (1 + 1) F) := LocalFieldTopology.generalLinear_nonarchimedean F (1 + 1)
  let : T2Space (GeneralLinear (1 + 1) F) := LocalFieldTopology.generalLinear_t2Space F (1 + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : μF.IsAddHaarMeasure := hμF
  let : Fintype (Classes F) := Fintype.ofFinite _
  intro _ _ μ _ _ _ _
  obtain ⟨G, d, h1, hm, hs, hG⟩ := exists_gauss ψ μF hζ H hH ε.val ε.property
  obtain ⟨k, hk⟩ := cutoff ψ μF hnull G d hG
  refine ⟨_, kpQuadraticGauss_finrank_le_one hn hζ H hH c hA hσ P hP hg G h1 hm hs rep rep_spec,
    fun b => ⟨k • P.torusEvaluationDual (torusPermutationConj σ hg b), fun v => ?_⟩⟩
  obtain ⟨B,hB,hT⟩ := kpWhittakerTranspose_simple_torusEvaluation hn P ψ i₀ hg μF hμF hnull I hI b μ v
  obtain ⟨A,hA',hcut⟩ := root_cutoff hn B hB
  obtain ⟨S,hc,ho,hsub,heq⟩ := hk A hA'
  obtain ⟨K,hBK,hK,hpre⟩ := hcut S hc ho hsub
  refine (hT K hBK hK).trans ?_
  refine (kpSimpleWhittakerCutoffIntegral_eq_integral_indicator hn P ψ i₀ hg μF b K.toSubgroup v).trans ?_
  rw [hpre]
  let l (t : Fˣ) := P.torusEvaluation (torusPermutationConj σ hg b)
    (P.torusRepresentation.obj.representation (kpSimpleGaussTorus hn i₀ hg t) v)
  refine (heq _ l (fun t => ?_) (fun y t => ?_)).trans ?_
  · rw [kpSimpleShellFunction_units, kpSimpleShellUnits_eq]
    let N := (LocalFieldData.ofInstances F).normalizedAbsUnits
    have ht : (((N t⁻¹ : ℝ≥0) : ℝ) : ℂ) = (LocalField.residueNormalizedAbsoluteValue F (t : F) : ℂ)⁻¹ := by
      unfold N
      rw [map_inv, Units.val_inv_eq_inv_val, normalizedAbsUnits_val, NNReal.coe_inv, Complex.ofReal_inv]
      rfl
    change _ * ((((N t⁻¹ : ℝ≥0) : ℝ) : ℂ) * l t) = _
    rw [ht, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr
      ((LocalField.residueNormalizedAbsoluteValue F).pos t.ne_zero).ne')]
  · unfold l
    rw [KPPrincipalSeriesCharacter.representation_kpSimpleGaussTorus_pow_mul hn P hg H c hA hσ y t v,
      P.torusEvaluation_smul_eq, kpRootPowerCharacter_succ_castSucc_apply_of_exceptional P i₀ H c hA hσ hP y]
  · rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, _root_.map_sum]
    congr 1

end Langlands.KazhdanPatterson.Quadratic
