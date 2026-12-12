import Langlands.Covering.KazhdanPatterson.KPExceptionalSphericalAveragingStatement
import Langlands.Covering.KazhdanPatterson.KPSphericalAveragingCanonical
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesCentralCharacterIso
import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesProof
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleHilbertShell
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle

/-! # The spherical averaging formula of Kazhdan and Patterson -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson

open Classification MeasureTheory
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u

private theorem kpExceptionalSphericalAveragingAtCover_of
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hn : (n : F) ≠ 0}
    {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
    {hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hunit : ∀ a b : Fˣ, a ∈ FML.unitGroup F → b ∈ FML.unitGroup F → H a b = 1)
    (htest : ∀ (a : Fˣ) (z : ℤ), FML.ord F (a : F) = z → ¬ (n : ℤ) ∣ z →
      ∃ b ∈ FML.unitGroup F, H b a ≠ 1)
    (hU : KPUnramifiedPrincipalSeriesAtCover σ hn H c hA hσ)
    (hE : KPExceptionalImageAtCover σ H c hn hA hσ) :
    KPExceptionalSphericalAveragingAtCover σ H c hn hA hσ := by
  intro D ε hD P hexc hunr hnorm g hg hgK U Q μ hμ J hJ E N₀ μN hμN hprob v hv z hz ℓ
  let : TopologicalSpace σ.Extension := D.topology
  have hωc : Continuous P.centralCharacter :=
    P.continuous_character.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨⟨P', ⟨hP'ω, hP'tame⟩, -⟩, -⟩ :=
    hU D ε hD P.centralCharacter hωc (fun a => P.coefficient a) hunr hnorm
  have hexc' : IsKPExceptionalCharacter σ H c hA hσ P'.centralCharacter := by
    rw [hP'ω]
    exact hexc
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let μF : Measure F := Measure.addHaar
  have hμF : μF.IsAddHaarMeasure := inferInstance
  let π : Fˣ := Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)
  have hπ : FML.ord F (π : F) = 1 := LocalField.ord_uniformizer F
  obtain ⟨⟨J', hJ'⟩, hSoc⟩ := hE D ε P' hexc' g hg (kpInversionMeasure D hn hg μF)
    (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg μF hμF).1
  have hω : Q.centralCharacter = (P'.weylTwist hg).centralCharacter := by
    change (P.weylTwist hg).centralCharacter = _
    rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist,
      KPPrincipalSeriesCharacter.centralCharacter_weylTwist, hP'ω]
  obtain ⟨Φ⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn Q (P'.weylTwist hg) hω
  let eΦ := SmoothRep.equivOfIso Φ
  let W := (Q.principalSeries hn).obj
  let j := SmoothRep.hom (W.subtype J.range)
  have hIrr := ((hE D ε P hexc g hg μ hμ).2 J hJ).1.1
  obtain ⟨e⟩ := (hSoc J' hJ').1.nonempty_equiv_of_subrepresentation hIrr
    (eΦ.toIntertwiningMap.comp j) (eΦ.injective.comp (W.subtype_injective J.range))
  let E' := kpPrincipalSeriesIntertwinerImage hn J'
  have he (x : σ.Extension) (y : E.obj) :
      e (E.obj.representation x y) = E'.obj.representation x (e y) :=
    e.toIntertwiningMap.isIntertwining _ _ x y
  have hv' : e v ∈ fixedVectors E'.obj.representation D.lift.range :=
    fun k => (he k.val v).symm.trans (congrArg e (hv k))
  let ℓ' : Module.Dual ℂ E'.obj := ℓ.comp e.symm.toLinearEquiv.toLinearMap
  have heq (x : σ.Extension) :
      ℓ' (E'.obj.representation x (e v)) = ℓ (E.obj.representation x v) := by
    change ℓ (e.symm (E'.obj.representation x (e v))) = _
    rw [← he, Representation.Equiv.symm_apply_apply]
  have hℓ : ℓ' (e v) = ℓ v := congrArg ℓ (e.symm_apply_apply v)
  have h := sphericalAveraging_canonical hA hσ hskew hunit htest hD P' hP'tame hexc'
    hπ μF hμF hg hgK J' hJ' μN hμN hprob (e v) hv' z hz ℓ'
  calc
    _ = ∫ k : N₀, ℓ' (E'.obj.representation (k.val * z.val.val) (e v)) ∂μN :=
      integral_congr_ae (Filter.Eventually.of_forall fun k => (heq (k.val * z.val.val)).symm)
    _ = _ := by simpa only [hℓ, ← hω] using h

/-- Kazhdan–Patterson, Theorem I.4.3. The canonical tame calculation passes to any
exceptional intertwining image through the irreducible socle of the target series. -/
theorem kpExceptionalSphericalAveraging : KPExceptionalSphericalAveragingStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hr habs hA σ hσ
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hskew := hilbert_swap hζ hH
  have hres := natCast_residue_ne_zero_of_abs_eq_one hn habs
  have htestLeft (a : Fˣ) (z : ℤ) (ha : FML.ord F (a : F) = z) :
      (∀ b ∈ FML.unitGroup F, H a b = 1) ↔ (n : ℤ) ∣ z :=
    hilbert_forall_unitGroup_eq_one_iff hζ hH hres a ha
  have hunit (a b : Fˣ) (ha : a ∈ FML.unitGroup F) (hb : b ∈ FML.unitGroup F) :
      H a b = 1 :=
    ((htestLeft a 0 (FML.ord_unitGroup F a ha)).mpr (dvd_zero _)) b hb
  have htest (a : Fˣ) (z : ℤ) (ha : FML.ord F (a : F) = z) (hz : ¬ (n : ℤ) ∣ z) :
      ∃ b ∈ FML.unitGroup F, H b a ≠ 1 := by
    classical
    by_contra h
    apply hz ((htestLeft a z ha).mp fun b hb => ?_)
    have hb' : H b a = 1 := not_not.mp fun hne => h ⟨b, hb, hne⟩
    rw [hskew b a, hb', inv_one]
  exact kpExceptionalSphericalAveragingAtCover_of hskew hunit htest
    (kpUnramifiedPrincipalSeries F (m + 1) n hζ hn H hH c hc ψ hψ (Nat.succ_pos m) habs hσ)
    (kpExceptionalImage F (m + 1) n hζ hn H hH c hc ψ hψ (Nat.succ_pos m) hσ)

end Langlands.KazhdanPatterson
