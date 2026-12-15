import Langlands.Covering.KazhdanPatterson.KPGenuineArchimedeanFactorStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalLineProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalComponentProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPCuspidalFixedNormTraceStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftFromTraces
import Langlands.Representation.Parabolic.LeviInflationAdmissibilityProof
import Langlands.Representation.CuspidalSupport.GroupTransport

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global NumberField _root_.Topology
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem small_opens_of_equiv {G H : Type} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] (e : G ≃* H) (he : IsHomeomorph e)
    (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ (L : Set G) ⊆ U := by
  have hc : Continuous e.symm := e.toEquiv.continuous_symm_iff.mpr he.isOpenMap
  obtain ⟨C, hC, hC'⟩ := exists_compact_mem_nhds (1 : H)
  have h : e.symm ⁻¹' U ∈ 𝓝 (1 : H) := hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean _ (inter_mem hC' h)
  have hLc : IsCompact (L : Set H) := hC.of_isClosed_subset L.isClosed fun x hx => (hL hx).1
  refine ⟨L.comap e.toMonoidHom he.continuous, ?_, ?_⟩
  · change IsCompact (e.toEquiv ⁻¹' (L : Set H))
    rw [← e.toEquiv.image_symm_eq_preimage]
    exact hLc.image hc
  · intro x hx
    have ht : e.symm (e x) ∈ U := (hL (show e x ∈ L from hx)).2
    simpa using ht

theorem kpIsotypicPullback {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {A : Type} [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A}
    {σ : RationalGL K r →* D.cocycle.Extension}
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
    {X : Submodule ℂ (Lp ℂ 2 ν)} {G H V : Type} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] {π : Representation ℂ H V}
    (e : G ≃* H) (j : G →* D.cocycle.Extension) {k : H →* D.cocycle.Extension}
    (hk : ∀ x, k x = j (e.symm x)) (h : IsKPL2RightTranslationIsotypic ν hν π k X) :
    IsKPL2RightTranslationIsotypic ν hν (π.comp e.toMonoidHom) j X := by
  have he (T : V →ₗ[ℂ] Lp ℂ 2 ν) (ht : ∀ g x, T (π g x) = kpL2RightAction ν hν (k g) (T x)) :
      ∀ g x, T ((π.comp e.toMonoidHom) g x) = kpL2RightAction ν hν (j g) (T x) := by
    intro g x
    change T (π (e g) x) = _
    rw [ht, hk, MulEquiv.symm_apply_apply]
  obtain ⟨⟨T, ⟨hT, ht⟩, hn⟩, hd⟩ := h
  refine ⟨⟨T, ⟨hT, he T ht⟩, hn⟩, hd.trans (Submodule.topologicalClosure_mono ?_)⟩
  refine iSup_le fun t => iSup_le fun h => ?_
  exact le_iSup₂_of_le t ⟨h.1, he t h.2⟩ le_rfl

private theorem small_opens_of_split {F G : Type} [Group G] [TopologicalSpace G]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r : ℕ} {A : Type} [CommGroup A]
    (σ : CentralTwoCocycle (GeneralLinear r F) A) (D : LocalSplitData (projection σ))
    (e : G ≃* σ.Extension) (he : @IsHomeomorph _ _ _ D.topology e) :
    ∀ U ∈ 𝓝 (1 : G), ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ (L : Set G) ⊆ U := by
  let := D.topology
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := LocalFieldTopology.generalLinear_nonarchimedean F r
  let := D.locallyCompactSpace
  let := D.nonarchimedeanGroup
  exact small_opens_of_equiv e he

theorem kpTransportedAdmissible {G H V : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ H V) (e : G ≃* H) (he : IsHomeomorph e) (hπ : IsAdmissible π) :
    IsAdmissible (π.comp e.toMonoidHom) :=
  isAdmissible_comp_continuousMulEquiv π
    ⟨e, he.continuous, e.toEquiv.continuous_symm_iff.mpr he.isOpenMap⟩ hπ

theorem kpFactorApply {G H L E : Type} [Group G] [Group H] [Group L] [Group E]
    (e : G ≃* H) (f : L ≃* H) (ι : G →* E) (j : H →* E)
    (h : ∀ x, j x = ι (e.symm x)) :
    ∀ x, j.comp f.toMonoidHom x = ι ((e.trans f.symm).symm x) := fun x => h (f x)

set_option maxHeartbeats 1000000 in
/-- The spherical line bound and genuine local components give the
archimedean factor for the number field cocycle. -/
theorem kpGenuineArchimedeanFactor_of_sphericalLine (hline : KPDiscreteSphericalLineStatement) :
    KPGenuineArchimedeanFactorStatement := by
  intro K _ _ n _ hζ m c hc ρ J hJ s hs hcoeff hTor _ _ A hOpen hproj ν hν hf ε hε X hX
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  refine kpDiscreteArchimedeanFactor K n (m + 1) (rootsOfUnity n K) A σ (Nat.succ_ne_zero _)
    (fun a => Subtype.ext a.property)
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    hOpen hproj ν hν X hX.2 ?_ ?_
  · rintro (v | v) hv
    · obtain ⟨D, he⟩ := exists_kpTwistedFactorSplit hζ c hc ρ hJ s hs v (hproj (.inl v))
      exact small_opens_of_split (kpFinitePlaceTwistedCocycle hζ v c hc ρ) D _ he
    · exact (hv ⟨v, rfl⟩).elim
  · have hgood := (eventually_kpNumberFieldTamePlaces (K := K) n).and hOpen
    let Bad := {i : KTheory.NumberFieldPlace K | ¬ (i ∈ kpNumberFieldTamePlaces (K := K) n ∧
      IsOpen (A.liftedLevel i : Set (A.localCocycle i).Extension))}
    have hb : Bad.Finite := hgood
    refine ⟨hb.toFinset, ?_⟩
    rintro (v | v) hv
    · obtain ⟨D, he⟩ := exists_kpTwistedFactorSplit hζ c hc ρ hJ s hs v (hproj (.inl v))
      let := D.topology
      let e := (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans
        (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm
      obtain ⟨U, _, _, π, ha, hi, hirr⟩ := kpDiscreteFiniteComponent K n hζ m c hc ρ J hJ s hs
        hcoeff hTor hOpen hproj ν hν hf v D he X hX.2
      refine ⟨U, inferInstance, inferInstance, π.comp e.toMonoidHom,
        kpTransportedAdmissible π e he ha, kpIsotypicPullback (π := π)
          (k := kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs) e
          (A.localEmbedding (.inl v)) (kpFactorApply
            (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs)
            (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ) (A.localEmbedding (.inl v))
            (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c hc ρ hJ s hs)
            (kpFinitePlaceAdelicEmbedding_apply hζ c hc ρ hJ s hs v)) hi, ?_⟩
      intro h
      have hg : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n ∧
          IsOpen (A.liftedLevel (.inl v) : Set (A.localCocycle (.inl v)).Extension) :=
        not_not.mp (mt hb.mem_toFinset.mpr h : Sum.inl v ∉ Bad)
      refine ⟨isCompact_kpLiftedLevel A v hg.1 (hproj _) hg.2, ?_⟩
      rw [fixedVectors_comp_eq_map]
      exact hline K n hζ m c hc ρ J hJ s hs hcoeff v hg.1 D
        (kpFinitePlaceCoefficientCharacter hζ v ε hε) U π hirr ha
        (kpFinitePlace_genuine_of_isotypic hζ v c hc ρ hJ s hs hε hX hi hirr)
    · exact (hv ⟨v, rfl⟩).elim

/-- Extract the archimedean occurrence of a genuine discrete representation. -/
theorem kpGenuineArchimedeanFactor : KPGenuineArchimedeanFactorStatement :=
  kpGenuineArchimedeanFactor_of_sphericalLine kpDiscreteSphericalLine

end Langlands.KazhdanPatterson
