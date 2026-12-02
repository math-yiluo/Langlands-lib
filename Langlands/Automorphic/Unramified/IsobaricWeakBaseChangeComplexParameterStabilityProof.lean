import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeComplexParameterStabilityStatement
import Langlands.Automorphic.Unramified.ComplexPlaceParameterTransportInvolution
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.CyclicWeakBaseChangeComplexPlaceComparisons
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeUniquenessProof
import Mathlib.Data.Multiset.Bind

/-! # Galois stability of the complex parameters of an isobaric weak base change -/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.LocalFactor.Archimedean

/-- At a fixed complex place, the parameter multiset is determined by the constituent multiset. -/
private theorem isobaricComplexPlaceParameters_perm
    {E : Type uE} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {D : IsobaricData E} {v : {v : NumberField.InfinitePlace E // v.IsComplex}}
    {ds es : List ComplexCharacterData}
    (hd : D.HasComplexPlaceParameter v ds) (he : D.HasComplexPlaceParameter v es) :
    ds.Perm es := by
  classical
  let parameter (c : PositiveRankCuspidalClass E) : Multiset ComplexCharacterData :=
    if h : ∃ xs, c.HasComplexPlaceParameter v xs then
      (Classical.choose h : List ComplexCharacterData)
    else 0
  have parameter_eq (c : PositiveRankCuspidalClass E) {xs : List ComplexCharacterData}
      (hx : c.HasComplexPlaceParameter v xs) : parameter c = (xs : Multiset _) := by
    have hc : ∃ ys, c.HasComplexPlaceParameter v ys := ⟨xs, hx⟩
    simp only [parameter, dite_eq_left hc]
    exact Multiset.coe_eq_coe.mpr (c.complexPlaceParameters_perm v (Classical.choose_spec hc) hx)
  have aggregate_eq {xs : List ComplexCharacterData} (hx : D.HasComplexPlaceParameter v xs) :
      (xs : Multiset ComplexCharacterData) = D.bind parameter := by
    obtain ⟨b, σ, hσ, d, hparam, hp⟩ := hx
    have hblocks : (fun j => parameter (σ j)) = fun j => (d j : Multiset ComplexCharacterData) :=
      funext fun j => parameter_eq (σ j) (hparam j)
    calc
      (xs : Multiset ComplexCharacterData) = (List.ofFn d).flatten :=
        Multiset.coe_eq_coe.mpr hp
      _ = ((Finset.univ : Finset (Fin b)).val.map
          (fun j => (d j : Multiset ComplexCharacterData))).join := by
        rw [Fin.univ_val_map,
          List.ofFn_comp' d (fun xs => (xs : Multiset ComplexCharacterData))]
        exact (Multiset.coe_join (List.ofFn d)).symm
      _ = D.bind parameter := by
        rw [← hσ, Multiset.bind_map, hblocks, Multiset.bind]
  exact Multiset.coe_eq_coe.mp ((aggregate_eq hd).trans (aggregate_eq he).symm)

private theorem complexPlaceParameterTransport_perm
    {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : {v : NumberField.InfinitePlace F // v.IsComplex})
    (w : InfinitePlacesAbove E v.1) {ds es : List ComplexCharacterData} (h : ds.Perm es) :
    (complexPlaceParameterTransport v w ds).Perm (complexPlaceParameterTransport v w es) := by
  classical
  unfold complexPlaceParameterTransport
  split_ifs
  · exact h
  · exact h.map _

/-- The parameter lists of an isobaric weak base change above a complex place agree up to
permutation in the selected coordinate of the base place. -/
theorem isobaricWeakBaseChangeComplexParameterStability :
    IsobaricWeakBaseChangeComplexParameterStabilityStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ DE DF hbc v w w' ds ds' hds hds'
  let τ := (galoisPlacesAboveEquiv v w).symm w'
  have hτ : w'.1 = τ⁻¹ • w.1 :=
    (congrArg Subtype.val ((galoisPlacesAboveEquiv v w).apply_symm_apply w')).symm
  have hconj := isobaricWeakBaseChangeEquivariance.{uF, uE, uV, uW} F E
    (RingEquiv.refl F) τ.toRingEquiv (fun x => τ.commutes x) DF DE hbc
  change IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW} (DE.galoisConj τ)
    (DF.map (fun c => c.arithmeticComap (RingEquiv.refl F))) at hconj
  simp only [PositiveRankCuspidalClass.arithmeticComap_refl, Multiset.map_id'] at hconj
  have hstable : DE.galoisConj τ = DE :=
    IsobaricData.IsWeakBaseChangeOf.unique_of_eulerConstituentRecovery
      (cuspidalSpectralRigidity.{uE, uW}).2.2 hconj hbc
  have htransport : (DE.galoisConj τ).HasComplexPlaceParameter (complexPlaceAbove v w)
      (complexPlaceParameterTransport v w (complexPlaceParameterTransport v w' ds')) := by
    obtain ⟨b, σ, hσ, d, hd, hp⟩ := hds'
    refine ⟨b, fun j => (σ j).galoisConj τ, ?_,
      fun j => complexPlaceParameterTransport v w (complexPlaceParameterTransport v w' (d j)),
      ?_, ?_⟩
    · simp only [IsobaricData.galoisConj, ← hσ, Multiset.map_map, Function.comp_def]
    · intro j
      dsimp only
      have h := hd j
      generalize σ j = c at h ⊢
      rcases c with ⟨r, c⟩
      obtain ⟨T, rfl⟩ := c.exists_representative
      exact hasComplexPlaceParameter_galoisConj T v w w' τ hτ h
    · simpa only [complexPlaceParameterTransport_flatten_ofFn] using
        complexPlaceParameterTransport_perm v w (complexPlaceParameterTransport_perm v w' hp)
  rw [hstable] at htransport
  have hp := complexPlaceParameterTransport_perm v w
    (isobaricComplexPlaceParameters_perm hds htransport)
  rw [complexPlaceParameterTransport_involutive v w (complexPlaceParameterTransport v w' ds')]
    at hp
  exact hp

end Langlands.Automorphic.Unramified
