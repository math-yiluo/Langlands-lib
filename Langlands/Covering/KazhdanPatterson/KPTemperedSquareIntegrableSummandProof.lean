import Langlands.Covering.KazhdanPatterson.KPTemperedSquareIntegrableSummandStatement
import Langlands.Covering.KazhdanPatterson.KPTemperedPower
import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiency
import Langlands.Covering.KazhdanPatterson.KPCasselmanUnitarity
import Langlands.Covering.KazhdanPatterson.KPSteinbergExponentUniqueness
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.KPParabolicReciprocity
import Langlands.Covering.KazhdanPatterson.CoverInductionGrowth
import Langlands.Covering.KazhdanPatterson.CoverNormalizedInductionUnitarity
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductUnitarity
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof

/-! # The square-integrable inducing data for a genuine tempered representation -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open TemperedSummand

attribute [local instance] trivialCoefficientAction

section OneCover

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (P : KPGenuineSmoothRep.{0, 0} σ D.topology ε)

include hn in
private theorem factor_admissible (hi : letI := D.topology; P.obj.IsIrreducible) :
    letI := D.topology; P.obj.IsAdmissible := by
  let := D.topology
  let := D.isTopologicalGroup
  let e := kpWholeLeviEquiv σ D
  have h := (smoothPullback_isIrreducible_iff e P.obj).mpr hi
  exact (isAdmissible_comp_continuousMulEquiv_iff P.obj.representation e).mp
    (kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory Finset.univ _ h)

private theorem factor_unitarizable (hr : 0 < r)
    (hi : letI := D.topology; P.obj.IsIrreducible)
    (ha : letI := D.topology; P.obj.IsAdmissible)
    (hc : letI := D.topology; Nonempty (UnitaryCentralCharacter P.obj.representation))
    (hs : HasStrictKPMaximalJacquetSpectra σ D hn ε P) :
    letI := D.topology; IsUnitarizable P.obj.representation := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := D.locallyCompactSpace
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  exact kpIsUnitarizable_of_strictMaximalJacquetSpectra σ D hn ε kpCasselmanSufficiency hr P
    Measure.haar hi ha hc hs

set_option maxHeartbeats 1500000 in
private theorem split_induction (hi : letI := D.topology; P.obj.IsIrreducible)
    (B : BlockShape r) (τ : KPGenuineLeviSmoothRep.{0, 0} σ D.topology ε B)
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (hq : letI := D.topology; τ.obj.IsQuotient ((kpNormalizedJacquet σ D hn ε B).obj P).obj)
    (ha : letI := D.topology; τ.obj.IsAdmissible)
    (hu : letI := D.topology; IsUnitarizable τ.obj.representation) :
    letI := D.topology
    ∃ (ι : P ⟶ (kpNormalizedInduction σ D hn ε B).obj τ)
      (p : (kpNormalizedInduction σ D hn ε B).obj τ ⟶ P), ι ≫ p = 𝟙 P := by
  let := D.topology
  let := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let := D.locallyCompactSpace
  let := D.nonarchimedeanGroup
  let I := (kpNormalizedInduction σ D hn ε B).obj τ
  obtain ⟨b⟩ := hu
  have hIa := isAdmissible_kpNormalizedInduction σ D hn B ε τ ha
  have hIu : IsUnitarizable I.obj.representation := ⟨kpNormalizedInductionPositiveForm σ D hn B ε τ b⟩
  let : I.obj.representation.IsSemisimpleRepresentation := admissibleUnitarySemisimplicity σ.Extension
    (Aubert.General.compactOpenCofinal_of_nonarchimedean σ.Extension) _ _ hIa hIu
  obtain ⟨q, hq⟩ := hq
  have hq₀ : SmoothRep.hom q ≠ 0 := by
    obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero _ hτ
    obtain ⟨w, hw⟩ := hq v
    intro h
    rw [h] at hw
    exact hv hw.symm
  let e := kpNormalizedFrobenius σ D hn B ε P τ
  let f := e.symm (SmoothRep.hom q)
  have hf : f ≠ 0 := fun h => hq₀ (e.symm.injective (h.trans (map_zero e.symm).symm))
  let : P.obj.representation.IsIrreducible := hi
  have hinj := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  obtain ⟨g, hg⟩ := TensorDecomposition.exists_intertwining_retraction f hinj
  refine ⟨ObjectProperty.homMk (SmoothRep.ofHom f), ObjectProperty.homMk (SmoothRep.ofHom g), ?_⟩
  apply ObjectProperty.hom_ext
  apply SmoothRep.hom_ext'
  ext v
  exact hg v

end OneCover

set_option maxHeartbeats 4000000 in
/-- Zou, Lemma 3.19, existence of square-integrable inducing data and a splitting. -/
theorem kpTemperedSquareIntegrableSummand : KPTemperedSquareIntegrableSummandStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε SquareIntegrable Tempered r hr P hP
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := (D r).locallyCompactSpace
  let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  obtain ⟨hi, ht⟩ := hP
  obtain ⟨χ, _⟩ := (ht Measure.haar).2
  obtain ⟨B, ⟨τ, hτ, hq, hu⟩, hmax⟩ := exists_maximal hn ε hr (K r) H c (D r) P hi ⟨χ⟩
  have hB := CuspidalSupport.length_pos_of_pos B hr
  have hskew := hilbertParameter_skew hζ hH
  have hrad := hilbertParameter_radical hζ hA hH
  have hskew' (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    simp only [MonoidHom.inv_apply]
    rw [hskew a b, inv_inv, inv_mul_cancel]
  have hdiag (s : ℕ) (t v : Fin s → Fˣ) :
      (G s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v := by
    have he : steinbergKPCocycle (hc s) (ψ s) n hn hA H c = G s :=
      steinbergKPCocycle_eq_twist_zero (hc s) (ψ s) hn hA H c
    rw [← he]
    exact steinbergKPCocycle_diagonal (hc s) (ψ s) n hn hA H c
      (fun i x y => hψ s (TypeARoot.simple i) x y) hskew' t v
  let m := kpSteinbergBlockMapData hn hA H c hc ψ hψ hskew hr B
  let κ := fun i => K (B.size i)
  let T := fun i => D (B.size i)
  have hτa := leviPreimage_isAdmissible_of_isIrreducible (G r) (D r) hn B τ.obj hτ
  obtain ⟨π, ω, hπ, hdec⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
    B n (G r) hn (D r) ε κ H c m hA T hB τ hτ hτa
  have hunit := unitary_of_unitBlocks (G r) (D r) hn B ε κ H c m hA T hB π ω τ hdec hπ hu
  have hs := strict_of_maximal B K hn H c ε D m hB π τ hdiag hskew hrad ω hπ hdec hr P hi ht hq hu hmax
  refine ⟨B, hB, π, ω, m, τ, ?_, hdec, ?_⟩
  · intro i
    refine ⟨hπ i, fun μ _ => ?_⟩
    exact kpCasselmanSufficiency F (B.size i) n (B.positive i) hn (G (B.size i)) (T i) ε (π i)
      μ (hunit i) (hs i)
  · have ha := fun i => factor_admissible (G (B.size i)) (T i) hn ε (π i) (hπ i)
    have hb := fun i => factor_unitarizable (G (B.size i)) (T i) hn ε (π i) (B.positive i)
      (hπ i) (ha i) (hunit i) (hs i)
    have hτu := IsGenuineMetaplecticTensorProduct.admissible_and_isUnitarizable B n (G r) hn (D r)
      ε κ H c m hA T hB π ha hb ω τ hdec
    exact split_induction (G r) (D r) hn ε P hi B τ hτ hq hτu.1 hτu.2

end Langlands.KazhdanPatterson
