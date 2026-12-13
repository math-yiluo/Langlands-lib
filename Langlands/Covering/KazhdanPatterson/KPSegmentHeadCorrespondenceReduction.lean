import Langlands.Covering.KazhdanPatterson.KPSegmentHeadCorrespondenceReductionStatement
import Langlands.Covering.KazhdanPatterson.KPHeadLiftInduction
import Langlands.Covering.KazhdanPatterson.KPHeadLiftExistence
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof
import Langlands.Covering.KazhdanPatterson.KPEssentiallySquareIntegrableSegmentHeadProof
import Langlands.Covering.KazhdanPatterson.KPSegmentRealRecenter
import Langlands.Covering.KazhdanPatterson.KPSegmentPresentation

/-! # Reduction of the segment correspondence to lifting and linear classification results -/

namespace Langlands.KazhdanPatterson

open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment)

attribute [local instance] trivialCoefficientAction

/-- The order criterion, induction by the last position, central character change and
recentering of the classification together give the segment correspondence. -/
theorem kpSegmentHeadCorrespondence_of_inputs : KPSegmentHeadCorrespondenceReductionStatement := by
  intro hFK hu hJac hExp hGL F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε T Sq
  constructor
  · intro Δ A ha ωρ hωρ π hπ ω hω ht s
    note_term hcrit := kpCuspidalHeadCriterion hJac hGL F n hζ hn hA H hH c hc ψ hψ D ε
      Δ A ha ωρ hωρ π hπ ω hω ht
    refine ⟨hcrit.1, hcrit.2, ?_⟩
    intro hs S hstart hlen Δs hr hd πs hπs hx ωt hg he
    note_term hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct F n
      hζ hn hA H hH c hc ψ hψ D ε
    have hpow : ∀ ζ : rootsOfUnity n F, ωρ ζ ^ s = 1 :=
      (scalarOrder_dvd_iff n ωρ s).mp (dvd_refl s)
    note_term hlift := kpHeadLift_of_length hζ hn hA H hH c hc ψ hψ hFK hJac hExp hGL
      D ε hcalc Δs A ha ωρ hωρ hpow πs hπs S.val.length S rfl hstart hr hx Δ rfl hlen.symm hd π hπ
    note_term hlin := kpLinearProperties_reindex hd π.representation ω ((hGL F).2.1 Δ π hπ) hω
    refine ⟨?_, hlift ωt⟩
    exact exists_kpHead_of_lift hζ hn hA H hH c hc ψ hψ hFK hu D ε hcalc S
      (π.representation.comp (GeneralLinear.reindex (finCongr hd)).toMonoidHom) ω hlin.1 hlin.2 ht
      hlift ωt hg he
  · intro r hr L hs
    note_term hy := kpEssentiallySquareIntegrableSegmentHead F n hζ hn hA H hH c hc ψ hψ D ε r hr L hs
    refine hy.elim fun S hy => hy.elim fun χ hy => hy.elim fun X hh => ?_
    note_term hhead := (S.constituents_of_support_eq (S.recenter 0) rfl rfl
      (S.recenter_support 0).symm χ X).2 hh.1
    exact ⟨S.recenter 0, χ, X, (S.recenter_start 0).trans (by simp), hhead, hh.2⟩

end Langlands.KazhdanPatterson
