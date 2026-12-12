import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableProductTemperedStatement
import Langlands.Covering.KazhdanPatterson.KPGeometricDisc
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCentralModulus
import Langlands.Covering.KazhdanPatterson.KPWeakClassContragredient
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Covering.KazhdanPatterson.KPProductExchangeStep
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Representation.Category.CentralCharacterRegularity

/-! # Temperedness of the product of square-integrable genuine representations -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

private theorem factor_unitDisc {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {s n : ℕ} (hs : 0 < s)
    (σ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : KPGenuineSmoothRep.{0,0} σ D.topology ε) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    π.obj.IsAdmissible → (∀ (μ : Measure Q) [μ.IsHaarMeasure], π.obj.IsSquareIntegrableModuloCenter μ) →
      Nonempty (UnitaryCentralCharacter π.obj.representation) ∧
      HasBoundedKPMaximalJacquetSpectra σ D hn ε π := by
  cases s with
  | zero => omega
  | succ m =>
    let := D.topology
    let := D.isTopologicalGroup
    let := LocalFieldTopology.generalLinear_locallyCompactSpace F (m+1)
    let := D.locallyCompactSpace
    let := D.t2Space
    intro Q hadm hsq
    let : MeasurableSpace Q := borel Q
    let : BorelSpace Q := ⟨rfl⟩
    have h := hsq (Measure.haar : Measure Q)
    exact ⟨⟨h.choose⟩, fun i => maximal_unitDisc_of_squareIntegrable σ D hn ε π i
      Measure.haar hadm h⟩

set_option maxHeartbeats 2200000 in
/-- Products of square-integrable genuine factors are tempered modulo the centre. -/
theorem kpSquareIntegrableProductTempered : KPSquareIntegrableProductTemperedStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H _ c hc ψ _ K G D ε Sq r B hB π ω P hπ hP
  let := (D r).topology
  let := (D r).isTopologicalGroup
  have hr : 0 < r := Nat.zero_lt_of_lt (B.index ⟨0,hB⟩ ⟨0,B.positive ⟨0,hB⟩⟩).isLt
  have hfac (i : Fin B.length) := factor_unitDisc (B.positive i) (G (B.size i)) (D (B.size i))
    hn ε (π i) (kpGenuine_isAdmissible_of_isIrreducible' (K := K) (D := D) hn (π i) (hπ i).1)
    (hπ i).2
  let instD : ∀ i, TopologicalSpace (G (B.size i)).Extension := fun i => (D (B.size i)).topology
  let u := fun i => (hfac i).1.some
  let χ := fun i => (u i).character
  have hω : P.obj.HasCentralCharacter ω := hP.hasScalarCharacter
  have : Nontrivial P.obj := hP.nontrivial hr
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  have hnorm : ∀ z, ‖(ω z : ℂ)‖ = 1 :=
    hτ.norm_character_eq_one_of_weighted_sum_eq_zero B n (G r) hn (D r) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB χ (fun i => (u i).acts)
      (fun _ => 0) (fun i z => by rw [Real.rpow_zero]; exact (u i).norm_eq_one z) (by simp)
  have hunit : Nonempty (UnitaryCentralCharacter P.obj.representation) :=
    ⟨⟨ω, SmoothRep.HasCentralCharacter.isOpen_ker P.obj hω, hnorm, hω⟩⟩
  have hadm : P.obj.IsAdmissible :=
    isAdmissible_of_equiv (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))
      (isAdmissible_kpNormalizedInduction (G r) (D r) hn B ε τ
        (leviPreimage_isAdmissible_of_isIrreducible (G r) (D r) hn B τ.obj hτ.1))
  have hcuts := sourceCuts_of_tensor B K hn H c ε D m hB π τ ω hτ (fun i => (hπ i).1)
    (fun i => (hfac i).1) (fun i => (hfac i).2)
  have hd := maximal_unitDisc_of_sourceCuts (G r) (D r) hn ε B τ P e hcuts
  intro Q μ _
  exact tempered_of_maximal_unitDisc F r n hr hn (G r) (D r) ε P μ hadm hunit hd

end Langlands.KazhdanPatterson
