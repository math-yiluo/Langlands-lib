import Langlands.Covering.KazhdanPatterson.KPUnitarySatakeExpansion
import Langlands.Covering.KazhdanPatterson.KPInvariantSpectralExpansionStatement
import Langlands.Automorphic.AssociatedPresentationSpectrum
import Langlands.Automorphic.ContragredientSphericalSpectrum
import Langlands.Automorphic.CuspidalUnitaryLocalUnitarityProof
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof

/-! # Unitary Satake parameters of the prescribed cuspidal singletons -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Global.FiniteAdelicGL Langlands.Automorphic
open Langlands.Unramified Langlands.CompactSplitting Langlands.Global.CompletionPadic
open scoped NumberField

/-- The unit of the corner detects a nonzero fixed space on any representation
whose intertwiner images span a representation containing a fixed vector. -/
private theorem fixed_ne_bot {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {U W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (μ : Measure G) [μ.IsHaarMeasure]
    {ρ : Representation ℂ G U} {σ : Representation ℂ G W} (hρ : IsSmooth ρ) (hσ : IsSmooth σ)
    (L : OpenSubgroup G) (hc : IsCompact (L : Set G)) (htop : isotypicPart ρ σ = ⊤)
    (x : fixedVectors σ L.toSubgroup) (hx : x ≠ 0) : fixedVectors ρ L.toSubgroup ≠ ⊥ := by
  intro hbot
  have hz (v : fixedVectors ρ L.toSubgroup) :
      Hecke.cornerAction μ ρ hρ L hc 1 v = (0 : ℂ) • v := by
    have hv : v = 0 := by
      exact Subtype.ext (show (v : U) = 0 from hbot.le v.property)
    rw [hv, map_zero, smul_zero]
  have he := Hecke.cornerAction_scalar_of_isotypicPart_eq_top μ ρ hρ σ hσ L hc htop 1 0 hz x
  rw [map_one, Module.End.one_apply, zero_smul] at he
  exact hx he

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

set_option maxHeartbeats 2400000 in
/-- Even when the presentation attached to the supplied system has reducible
factors, its spectrum at every specified place has a unitary realization. -/
theorem kpUnitarySatakeParameter_of_splitCentre (S : CuspidalOperatorRealization K r)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (u : SpectralSystem (FinitePlace K) (r + 1))
    (hu : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.isoClass u)
    (v : FinitePlace K) (hv : v ∉ u.exceptional) :
    KPUnitarySatakeParameter (padicField v) (u.eigenvalues v hv) := by
  obtain ⟨P, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S u).mp hu
  obtain ⟨B, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence K r S
  obtain ⟨Q, hQ⟩ := S.exists_presentation_of_finiteSlice B hI hA
  have hU := cuspidalSplitCentreUnitaryCentralCharacter K r S hS
  refine ⟨(Q.localComponent v).padicObject (hQ v).1 (hQ v).2,
    cuspidalUnitaryLocalUnitarity K r S hU Q v (hQ v).1 (hQ v).2, ?_⟩
  suffices hh : (Q.localComponent v).HasSphericalHeckeSpectrum (P.spectralSystem.eigenvalues v hv) by
    exact hh
  refine ⟨?_, P.localComponent_standardHeckeOperator_eq v Q _ (P.hasSpectrum v hv)⟩
  obtain ⟨x, hx⟩ := P.exists_spherical_ne_zero v hv
  have : (sphericalHaar (padicField v) r).IsHaarMeasure := sphericalHaar_isHaar (padicField v) r
  exact fixed_ne_bot (sphericalHaar (padicField v) r) (Q.localComponent v).isSmooth_canonical
    (S.realization.localRepresentation_isSmooth_canonical v) (sphericalOpenSubgroup (padicField v) r)
    (sphericalOpenSubgroup_isCompact (padicField v) r) (Q.localComponent_isotypicPart_eq_top v) x hx

namespace KPSphericalCuspidalFamily

open IsDedekindDomain Filter NumberField KTheory GlobalClassFieldTheory.Reciprocity

variable {n : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
  FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {V : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e V)

/-- Satake parameters of the specified system outside the entire test set. -/
def parameters (w : {v // v ∉ V}) : Eigenvalues (r + 1) :=
  i.val.2.eigenvalues w.val (fun hw => w.property (i.property.1 hw))

theorem unitary (w : {v // v ∉ V}) :
    KPUnitarySatakeParameter (padicField w.val) (i.parameters w) :=
  kpUnitarySatakeParameter_of_splitCentre i.val.1 i.property.2.2.1 i.val.2
    i.property.2.1 w.val (fun hw => w.property (i.property.1 hw))

theorem isobaric :
    KPHasIsobaricParameters (V := V)
      (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass))
      i.parameters := by
  let C := PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass
  have hC : PositiveRankCuspidalClass.HasSpectralSystem.{0, 0} C i.val.2 := i.property.2.1
  obtain ⟨t, ht⟩ : ∃ t : SpectralSystem (Global.FinitePlace K) (IsobaricData.ofCuspidal C).rank,
      i.val.2.SameEulerPolynomials t := by
    rw [IsobaricData.rank_ofCuspidal]
    exact ⟨i.val.2, SpectralSystem.sameEulerPolynomials_refl _⟩
  refine ⟨t, IsobaricData.hasSpectralSystem_ofCuspidal_of hC ht, ?_⟩
  filter_upwards [ht] with v hv hV ht'
  exact hv (fun hw => hV (i.property.1 hw)) ht'

end KPSphericalCuspidalFamily

end Langlands.KazhdanPatterson
