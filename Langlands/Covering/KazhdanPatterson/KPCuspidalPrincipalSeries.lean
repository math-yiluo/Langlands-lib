import Langlands.Covering.KazhdanPatterson.KPCuspidalSatakeParameters
import Langlands.Automorphic.AssociatedGammaPrincipalSeries
import Langlands.Automorphic.CuspidalUnitaryLocalGenericity
import Langlands.BaseChange.UnramifiedWeylJacquetSupport.SphericalGeneric
import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! # Linear principal series at the good places of the spherical family -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic NumberField IsDedekindDomain
open Langlands.Correspondence Langlands.Unramified Langlands.Unramified.SphericalExistence
open CompletionPadic Langlands.HarmonicAnalysis Langlands.CompactSplitting

section Local

attribute [local instance] heckeFieldTopology heckeGeneralLinearTopology
  heckeGeneralLinearTopologicalGroup

/-- Every generic spherical object on a p-adic field is the entire principal
series for the weakly increasing ordering of the norms. -/
theorem exists_ordered_series_equiv {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
    {r : ℕ} (A : AutomorphicObject.{0, 0} F r.succPNat) {s : Eigenvalues (r + 1)}
    (hs : HasSphericalSpectrum F A s) (ψ : NontrivialAdditiveCharacter F)
    (hg : Whittaker.IsGeneric ψ r A.obj.representation) :
    ∃ z : Fin (r + 1) → ℂˣ, Eigenvalues.ofTuple z = s ∧
      Monotone (fun i => ‖(z i : ℂ)‖) ∧ Nonempty ((principalSeriesOfTuple F z).Equiv A.obj.representation) := by
  obtain ⟨a, rfl, ha⟩ := hs
  let w := Tuple.sort (fun i => ‖(a i : ℂ)‖)
  let z := a ∘ w
  have hz : Monotone (fun i => ‖(z i : ℂ)‖) := Tuple.monotone_sort (fun i => ‖(a i : ℂ)‖)
  have he := Eigenvalues.ofTuple_reindex a w
  obtain ⟨B, hB⟩ := exists_sphericalConstituentOfTuple.{0, 0} F z
  obtain ⟨e⟩ := sphericalConstituentUniqueness p F r z a he B A hB ha
  have h := (isSphericalConstituent_iff_of_equiv F z e).mp hB
  obtain ⟨q, hq⟩ := exists_principalSeries_quotient_of_generation F
    (orderedUnramifiedSphericalGeneration F) z hz A.obj.representation A.obj.isSmooth h.1 h.2
  have hi := BaseChange.WeylJacquet.orderedPrincipalSeries_quotient_injective F z hz ψ hg.2.2 q hq
  exact ⟨z, he, hz, ⟨q.ofBijective ⟨hi, hq⟩⟩⟩

end Local

variable {K : Type} [Field K] [NumberField K] {r : ℕ}

/-- The principal series of an ordered parameter tuple, pulled to the
absolute-value completion used in the KP character identity. -/
def kpCompletionPrincipalSeries (v : Global.FinitePlace K)
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (z : Fin (r + 1) → ℂˣ) :=
  show Representation ℂ (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) _ from
    (principalSeriesOfTuple (padicField v) z).comp
      (Matrix.GeneralLinearGroup.map ev.symm.toRingHom)

variable [CompactSpace (AdeleQuotient K)]

attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup
  kpGlobalLiftSmoothGroup kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
  LocalRealization.localRealizationSpaceAddCommGroup

private theorem component_of_equiv {S : CuspidalOperatorRealization K r}
    (P : CuspidalSpectralPresentation.{0,0} S) (v : Global.FinitePlace K)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (FiniteLocalGL K (r+1) v) W}
    (e : τ.Equiv (P.localComponent v).representation) :
    IsCuspidalRealizationLocalComponent S v τ := by
  let L := P.localComponent v
  let i := S.realization.localSubspaceInclusion v L (P.localComponent_le_full v)
  let f := i.comp e.toIntertwiningMap
  obtain ⟨x, hx⟩ := CuspidalWhittaker.exists_ne_zero_of_ne_bot L (P.localComponent_ne_bot v)
  obtain ⟨y, rfl⟩ := e.surjective x
  have hne : f y ≠ 0 := by
    intro h
    apply hx
    apply S.realization.localSubspaceInclusion_injective v L (P.localComponent_le_full v)
    exact h.trans (map_zero i).symm
  refine ⟨⟨f, fun hf => hne (LinearMap.congr_fun hf y)⟩, ?_⟩
  have : S.realization.IsIrreducible := S.irreducible
  apply S.realization.isotypicPart_eq_top_of_ne_bot v
  intro hbot
  have hm := range_le_isotypicPart τ (S.realization.localRepresentation v) f
    (show f y ∈ LinearMap.range f.toLinearMap from ⟨y, rfl⟩)
  rw [hbot, Submodule.mem_bot] at hm
  exact hne hm

private theorem principal_of_system {S : CuspidalOperatorRealization K r}
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    {u : SpectralSystem (Global.FinitePlace K) (r+1)}
    (hu : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0,0} S.isoClass u)
    (v : Global.FinitePlace K) (hv : v ∉ u.exceptional) :
    ∃ z : Fin (r+1) → ℂˣ, Eigenvalues.ofTuple z = u.eigenvalues v hv ∧
      Monotone (fun i => ‖(z i : ℂ)‖) ∧ (principalSeriesOfTuple (padicField v) z).IsIrreducible ∧
      IsCuspidalRealizationLocalComponent S v (principalSeriesOfTuple (padicField v) z) := by
  obtain ⟨P, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S u).mp hu
  have hI : (P.localComponent v).IsIrreducible :=
    (P.presentation.localComponent_isIrreducible_iff P.finiteSlice.nonzero v).mpr
      (P.unramified.irreducible v hv)
  have hA : (P.localComponent v).IsAdmissible :=
    (P.presentation.localComponent_isAdmissible_iff P.finiteSlice.nonzero v).mpr
      (P.unramified.admissible v hv)
  let F := padicField v
  let A := (P.localComponent v).padicObject hI hA
  have ho : HasSphericalHeckeSpectrum F A (P.spectralSystem.eigenvalues v hv) :=
    (hasSphericalHeckeSpectrumClass_classOf _ A _).mp
      (((P.localComponent v).hasSphericalHeckeSpectrumClass_iff hI hA _).mpr (P.hasSpectrum v hv))
  have hu := cuspidalSplitCentreUnitaryCentralCharacter K r S hS
  obtain ⟨ψ⟩ := padicUnitaryAdditiveCharacterExists F F.canonicalTopologicalData
  obtain ⟨z, hz, hm, ⟨e⟩⟩ := exists_ordered_series_equiv F A
    (hasSphericalSpectrum_of_hasSphericalHeckeSpectrum F A _ ho) ψ
    (cuspidalUnitaryLocalGenericity K r S hu P v hI hA ψ)
  exact ⟨z, hz, hm, (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e).mpr A.property.1,
    component_of_equiv P v e⟩

/-- The unramified linear component in the KP family is an irreducible
principal series in the field coordinates of the character lift. -/
theorem KPSphericalCuspidalFamily.exists_principalSeries {n : ℕ}
    {e : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion}
    {V : Finset (Global.FinitePlace K)}
    (i : KPSphericalCuspidalFamily n r e V) (w : {v // v ∉ V}) :
    ∃ z : Fin (r+1) → ℂˣ, Eigenvalues.ofTuple z = i.parameters w ∧
      Monotone (fun j => ‖(z j : ℂ)‖) ∧
      (kpCompletionPrincipalSeries w.val (e w.val) z).IsIrreducible ∧
      IsCuspidalRealizationLocalComponent i.val.1 w.val
        ((kpCompletionPrincipalSeries w.val (e w.val) z).comp
          (Matrix.GeneralLinearGroup.map (e w.val).toRingHom)) := by
  obtain ⟨z, hz, hm, hi, hloc⟩ := principal_of_system i.property.2.2.1 i.property.2.1
    w.val (fun hw => w.property (i.property.1 hw))
  let a := Matrix.GeneralLinearGroup.map (n := Fin (r+1)) (e w.val).toRingHom
  let π := kpCompletionPrincipalSeries w.val (e w.val) z
  have he : π.comp a = principalSeriesOfTuple (padicField w.val) z := by
    apply MonoidHom.ext
    intro g
    apply congrArg (principalSeriesOfTuple (padicField w.val) z)
    ext j k
    simp [a]
  have hs : Function.Surjective a := by
    intro g
    refine ⟨Matrix.GeneralLinearGroup.map (e w.val).symm.toRingHom g, ?_⟩
    ext j k
    simp [a]
  exact ⟨z, hz, hm, (Clifford.isIrreducible_comp_iff_of_surjective a hs π).mp
    (he.symm ▸ hi), he.symm ▸ hloc⟩

end Langlands.KazhdanPatterson
