import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftedTraceIdentityStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoGlobalLiftExistenceStatement
import Langlands.Covering.KazhdanPatterson.KPMeticLocalComponentLiftStatement
import Langlands.Covering.KazhdanPatterson.KPLocalSplitDataOfTopology
import Langlands.Representation.Character.ProductTraceMultiplicityOneStatement

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Isotypic

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

/-- Replacing the local representation by an equivalent one preserves isotypicity
inside the very same subspace of the global Hilbert space. -/
theorem IsKPL2RightTranslationIsotypic.of_equiv
    {G : Type*} [Group G] {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G U} {τ : Representation ℂ G W} {j : G →* D.cocycle.Extension}
    {X : Submodule ℂ (Lp ℂ 2 ν)} (h : IsKPL2RightTranslationIsotypic ν hν π j X)
    (e : π.Equiv τ) : IsKPL2RightTranslationIsotypic ν hν τ j X := by
  let pull (T : U →ₗ[ℂ] Lp ℂ 2 ν) := T.comp e.symm.toLinearEquiv.toLinearMap
  have hp (T : U →ₗ[ℂ] Lp ℂ 2 ν) (hT : ∀ g x, T (π g x) = kpL2RightAction ν hν (j g) (T x))
      (g : G) (x : W) : pull T (τ g x) = kpL2RightAction ν hν (j g) (pull T x) :=
    (congrArg T (LinearMap.congr_fun (e.symm.isIntertwining' g) x)).trans (hT g _)
  obtain ⟨⟨T, ⟨hTX, hT⟩, hne⟩, hspan⟩ := h
  constructor
  · refine ⟨pull T, ⟨fun x => hTX _, hp T hT⟩, fun hz => hne ?_⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.symm.toLinearEquiv.surjective x
    exact LinearMap.congr_fun hz y
  · apply hspan.trans
    apply Submodule.topologicalClosure_mono
    refine iSup_le fun S => iSup_le fun hS => ?_
    refine le_iSup_of_le (pull S) (le_iSup_of_le ⟨fun x => hS.1 _, hp S hS.2⟩ ?_)
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := e.symm.toLinearEquiv.surjective x
    exact ⟨y, rfl⟩

end Isotypic

section Topology

private theorem splitOfEquiv {E E' G : Type} [Group E] [Group E'] [Group G]
    [TopologicalSpace G] [NonarchimedeanGroup G] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* G) (π' : E' →* G) (φ : E ≃* E') (hφ : ∀ x, π' x = π (φ.symm x))
    (hπ : IsLocalHomeomorph π) :
    ∃ B : LocalSplitData π', @IsHomeomorph _ _ _ B.topology φ := by
  obtain ⟨hgrp, hloc, hhom⟩ := induced_mulEquiv_topology φ.symm inferInstance inferInstance
    (π₁ := π') (π₂ := π) hφ hπ
  obtain ⟨B, hB⟩ := LocalSplitData.exists_topology_eq π' _ hgrp hloc
  refine ⟨B, ?_⟩
  rw [hB]
  let _ : TopologicalSpace E' := TopologicalSpace.induced φ.symm inferInstance
  let h := hhom.homeomorph
  have he : ((φ : _ → _)) = h.symm := by
    funext x
    apply φ.symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact (h.apply_symm_apply x).symm
  rw [he]
  exact h.symm.isHomeomorph

private theorem splitOfComposite {E E' E'' G : Type} [Group E] [Group E'] [Group E'']
    [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [TopologicalSpace E]
    (π : E' →* G) (π' : E'' →* G) (φ : E ≃* E') (ψ : E'' ≃* E')
    (hψ : ∀ x, π' x = π (ψ x))
    (h : ∃ B : LocalSplitData π, @IsHomeomorph _ _ _ B.topology φ) :
    ∃ B : LocalSplitData π', @IsHomeomorph _ _ _ B.topology (φ.trans ψ.symm) := by
  obtain ⟨B, hB⟩ := h
  let _ := B.topology
  have := B.isTopologicalGroup
  obtain ⟨C, hC⟩ := splitOfEquiv π π' ψ.symm hψ B.isLocalHomeomorph_projection
  let _ := C.topology
  exact ⟨C, (hB.homeomorph.trans hC.homeomorph).isHomeomorph⟩

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {m : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "C" => kpFinitePlaceTwistedCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φ" => (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans
  (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm

private theorem cochain_projection {G A : Type} [Group G] [CommGroup A]
    {σ τ : CentralTwoCocycle G A}
    (d : NormalizedTwoCocycle.MapData σ τ (MulEquiv.refl A).toMonoidHom
      (MulEquiv.refl G).toMonoidHom) (x : σ.Extension) :
    projection σ x = projection τ (NormalizedTwoCocycle.MapData.equivOfEquivs
      (MulEquiv.refl A) (MulEquiv.refl G) d x) := rfl

private theorem twisted_projection (v : HeightOneSpectrum (𝓞 K)) (x : (C).Extension) :
    projection C x = projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)
      (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ x) := by
  unfold kpFinitePlaceTwistedCoverEquiv
  exact cochain_projection _ x

set_option maxHeartbeats 400000 in
/-- The factor topology is realized by splitting data for the twisted local model. -/
theorem exists_kpTwistedFactorSplit (v : HeightOneSpectrum (𝓞 K))
    [TopologicalSpace ((D₀).localCocycle (.inl v)).Extension]
    [IsTopologicalGroup ((D₀).localCocycle (.inl v)).Extension]
    (hπ : IsLocalHomeomorph (projection ((D₀).localCocycle (.inl v)))) :
    ∃ B : LocalSplitData (projection C), @IsHomeomorph _ _ _ B.topology Φ := by
  have hNA := LocalFieldTopology.generalLinear_nonarchimedean
    (HeightOneSpectrum.adicAbv K v).Completion (m + 1)
  exact splitOfComposite
    (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ)) (projection C)
    (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs)
    (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ) (twisted_projection hζ c hc ρ v)
    (exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c hc ρ hJ s hs v hπ)

end Topology

/-- The rank-two twist-zero instance of the metic component lifting hypothesis. -/
def KPRankTwoMeticLocalLiftInput : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    (_hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot 3)
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (v : HeightOneSpectrum (𝓞 K)) (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    Continuous ev → Continuous ev.symm →
    (∀ x : K, ev (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ S : CuspidalOperatorRealization K 1, IsKPMeticLocalComponent n S v ev →
  ∀ D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ)),
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (τ : Representation ℂ (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v).Completion) W)
    (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
    (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v 0 hc ρ).Extension Wt),
    IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map ev.toRingHom)) ∧
    IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) 0 D
      (kpFinitePlaceCoefficientCharacter hζ v ε hε) τt τ

/-- The inputs for passing from the rank-two discrete trace comparison to a global lift. -/
def KPRankTwoLiftFromTracesStatement : Prop :=
  Character.ProductTraceMultiplicityOneStatement.{0, 0, 0, 0} →
  KPRankTwoMeticLocalLiftInput → KPRankTwoLiftedTraceIdentityStatement →
  KPRankTwoGlobalLiftExistenceStatement

set_option maxHeartbeats 3200000 in
/-- One product trace identity supplies a single subspace at every finite place. -/
theorem kpRankTwoLiftFromTraces : KPRankTwoLiftFromTracesStatement := by
  intro hsep hlocal htrace K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hπ
    ε hε e he heK ν hν hne hfin S hsplit hsph hmetic
  obtain ⟨V, hV⟩ := htrace K n hζ hc ρ J hJ s hs hcoeff hTor hopen hπ ε hε e he heK
    ν hν hne hfin S hsplit hsph hmetic
  choose D hD using fun v : V =>
    exists_kpTwistedFactorSplit hζ (m := 1) 0 hc ρ hJ s hs v.val (hπ (.inl v.val))
  choose W aW mW τ Wt aWt mWt τt hτ using fun v : V =>
    hlocal K n hζ hc ρ hcoeff v.val ε hε (e v.val) (he v.val).1 (he v.val).2
      (heK v.val) S (hmetic v.val) (D v)
  let _ := aW
  let _ := mW
  let _ := aWt
  let _ := mWt
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 0 hc ρ).Extension
  let _ : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.1).Completion 2
    exact (D v).totallyDisconnectedSpace
  let _ : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  let μ : ∀ v, Measure (G v) := fun _ => Measure.haar
  have : ∀ v, (μ v).IsHaarMeasure := fun v => by unfold μ; infer_instance
  have ht : ∀ v, IsAdmissible (τt v) := fun v => (hτ v).2.2.2.2.choose
  obtain ⟨ι, X, U, aU, mU, π, hA, hX, hsum⟩ := hV W τ D Wt τt
    (fun v => ⟨(hτ v).1, hD v, (hτ v).2⟩) μ ht
  let _ := aU
  let _ := mU
  obtain ⟨i, _, hi⟩ := hsep V G μ Wt τt ht ι U π hA
    (fun v => (hτ v).2.1) (fun j v => ((hX j).2.2 v).2) hsum
  refine ⟨X i, (hX i).1, fun v => ?_⟩
  by_cases hv : v ∈ V
  · let w : V := ⟨v, hv⟩
    obtain ⟨φ⟩ := hi w
    exact ⟨Wt w, W w, aWt w, mWt w, aW w, mW w, τt w, τ w,
      ((hX i).2.2 w).1.of_equiv φ, (hτ w).1, D w, hD w, (hτ w).2⟩
  · exact (hX i).2.1 v hv

end Langlands.KazhdanPatterson
