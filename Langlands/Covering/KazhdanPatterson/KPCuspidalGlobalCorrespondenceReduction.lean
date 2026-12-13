import Langlands.Covering.KazhdanPatterson.KPCuspidalGlobalCorrespondenceReductionStatement
import Langlands.Covering.KazhdanPatterson.KPLocalSplitDataOfTopology
import Langlands.Representation.Character.ProductTraceMultiplicityOne

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section FinitePlace

private theorem splitOfEquiv {E F G : Type*} [Group E] [Group F] [Group G]
    [TopologicalSpace G] [NonarchimedeanGroup G] [TopologicalSpace F] [IsTopologicalGroup F]
    (π : E →* G) (q : F →* G) (e : F ≃* E) (he : ∀ x, π x = q (e.symm x))
    (hq : IsLocalHomeomorph q) :
    ∃ Dv : LocalSplitData π, @IsHomeomorph _ _ _ Dv.topology e := by
  obtain ⟨hgrp, hloc, hhom⟩ := induced_mulEquiv_topology e.symm inferInstance inferInstance
    (π₁ := π) (π₂ := q) he hq
  obtain ⟨Dv, hDv⟩ := LocalSplitData.exists_topology_eq π _ hgrp hloc
  refine ⟨Dv, ?_⟩
  rw [hDv]
  let _ : TopologicalSpace E :=
    TopologicalSpace.induced e.symm inferInstance
  let h := hhom.homeomorph
  have he : ((e : _ → _)) = h.symm := by
    funext x
    apply e.symm.injective
    rw [MulEquiv.symm_apply_apply]
    exact (h.apply_symm_apply x).symm
  rw [he]
  exact h.symm.isHomeomorph

private theorem splitOfTwist {E H F G : Type*} [Group E] [Group H] [Group F] [Group G]
    [TopologicalSpace G] [NonarchimedeanGroup G] [TopologicalSpace F]
    (π : E →* G) (q : H →* G) (ψ : E ≃* H) (φ : F ≃* H) (he : ∀ x, π x = q (ψ x))
    (hq : ∃ D : LocalSplitData q, @IsHomeomorph _ _ _ D.topology φ) :
    ∃ Dv : LocalSplitData π, @IsHomeomorph _ _ _ Dv.topology (φ.trans ψ.symm) := by
  obtain ⟨D, hD⟩ := hq
  let _ := D.topology
  have := D.isTopologicalGroup
  obtain ⟨Dv, hv⟩ := splitOfEquiv π q ψ.symm he D.isLocalHomeomorph_projection
  let _ := Dv.topology
  exact ⟨Dv, hv.comp hD⟩

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

set_option hygiene false in
local notation "σv" => kpFinitePlaceTwistedCocycle hζ v c hc ρ

set_option hygiene false in
local notation "Φv" => ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans
  (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm)

set_option maxHeartbeats 300000 in
private theorem twistedSplit (v : HeightOneSpectrum (𝓞 K))
    [TopologicalSpace ((D₀).localCocycle (.inl v)).Extension]
    [IsTopologicalGroup ((D₀).localCocycle (.inl v)).Extension]
    (hπ : IsLocalHomeomorph (projection ((D₀).localCocycle (.inl v)))) :
    ∃ Dv : LocalSplitData (projection σv), @IsHomeomorph _ _ _ Dv.topology Φv := by
  have hNA : NonarchimedeanGroup (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) :=
    LocalFieldTopology.generalLinear_nonarchimedean _ r
  exact splitOfTwist (projection σv)
    (projection (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c hc ρ))
    (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ)
    (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs) (by rintro ⟨a, g⟩; exact Eq.refl g)
    (exists_kpFinitePlaceLocalSplitData_isHomeomorph hζ c hc ρ hJ s hs v hπ)

end FinitePlace

section Subspaces

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension} [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)

private theorem isotypic_equiv {G : Type} [Group G] {U W : Type} [AddCommGroup U]
    [Module ℂ U] [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G U}
    {τ : Representation ℂ G W} (e : π.Equiv τ) {j : G →* D.cocycle.Extension}
    {X : Submodule ℂ (Lp ℂ 2 ν)} (h : IsKPL2RightTranslationIsotypic ν hν π j X) :
    IsKPL2RightTranslationIsotypic ν hν τ j X := by
  let extend (T : U →ₗ[ℂ] Lp ℂ 2 ν) := T.comp e.symm.toLinearEquiv.toLinearMap
  have he (T : U →ₗ[ℂ] Lp ℂ 2 ν) (x : U) : extend T (e.toLinearEquiv x) = T x := by
    change T (e.toLinearEquiv.symm (e.toLinearEquiv x)) = _
    rw [LinearEquiv.symm_apply_apply]
  have he' (T : U →ₗ[ℂ] Lp ℂ 2 ν) (hT : (∀ x, T x ∈ X) ∧
      ∀ g x, T (π g x) = kpL2RightAction ν hν (j g) (T x)) :
      (∀ x, extend T x ∈ X) ∧
      ∀ g x, extend T (τ g x) = kpL2RightAction ν hν (j g) (extend T x) := by
    refine ⟨fun x => hT.1 _, fun g x => ?_⟩
    have heq : e.symm.toLinearEquiv (τ g x) = π g (e.symm.toLinearEquiv x) :=
      LinearMap.congr_fun (e.symm.isIntertwining' g) x
    change T (e.symm.toLinearEquiv (τ g x)) = _
    rw [heq, hT.2]
    rfl
  obtain ⟨⟨T, hT, hn⟩, hspan⟩ := h
  refine ⟨⟨extend T, he' T hT, fun h0 => hn ?_⟩,
    hspan.trans (Submodule.topologicalClosure_mono ?_)⟩
  · ext x
    rw [← he T x, h0]
    rfl
  · refine iSup₂_le fun F hF => le_iSup₂_of_le (extend F) (he' F hF) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, he F x⟩

end Subspaces

private theorem unique_of_large_sets {P X : Type} (disc : X → Prop) (lift : X → P → Prop)
    (V₀ : Finset P) (h : ∀ V : Finset P, V₀ ⊆ V →
      ∃ x, disc x ∧ (∀ v, lift x v) ∧ ∀ y, disc y → (∀ v ∉ V, lift y v) → y = x) :
    ∃ x, disc x ∧ (∀ v, lift x v) ∧ ∀ y, disc y → (∀ᶠ v in cofinite, lift y v) → y = x := by
  classical
  obtain ⟨x, hx, hl, -⟩ := h V₀ (Finset.Subset.refl _)
  refine ⟨x, hx, hl, fun y hy hyl => ?_⟩
  have hf := eventually_cofinite.mp hyl
  obtain ⟨z, -, -, hz⟩ := h (V₀ ∪ hf.toFinset) Finset.subset_union_left
  refine (hz y hy fun v hv => ?_).trans (hz x hx fun v _ => hl v).symm
  exact of_not_not fun hn => hv (Finset.mem_union.mpr (.inr (hf.mem_toFinset.mpr hn)))

private theorem eq_of_single_span {H E ι : Type} [Monoid H] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {R : Representation ℂ H E} {X : ι → Submodule ℂ E}
    {Y : Submodule ℂ E} {i : ι} (hi : ∀ j, j = i)
    (hX : Langlands.Analysis.IsIrreducibleSubrepresentation R (X i))
    (hY : Langlands.Analysis.IsIrreducibleSubrepresentation R Y)
    (h : Y ≤ (⨆ j, X j).topologicalClosure) : Y = X i := by
  have hs : (⨆ j, X j) ≤ X i := iSup_le fun j => le_of_eq (congrArg X (hi j))
  have hle := h.trans (Submodule.topologicalClosure_mono hs)
  rw [hX.1.submodule_topologicalClosure_eq] at hle
  exact (hX.2.2.2 Y hle hY.1 hY.2.2.1).resolve_left hY.2.1

open MeasureTheory.Measure

set_option maxHeartbeats 3000000 in
/-- The trace argument uses local lifting only under Assumption 1 and triviality on the
split centre of the given cuspidal representation. -/
theorem kpCuspidalGlobalCorrespondence_of_restricted_local
    (hlocal :
      ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
        (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
      ∀ (c : ℤ), KPMezoAssumptionOne n (r' + 1) c →
      ∀ (hc : ∀ v : KTheory.NumberFieldPlace K,
          (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
            Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
        (ρ : ∀ v : KTheory.NumberFieldPlace K,
          (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
        (_hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
          (a b : (placeCompletion K v)ˣ),
          ρ v (typeASteinbergDefect α a b) =
            (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
        (v : HeightOneSpectrum (𝓞 K)) (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
        (ev : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
        Continuous ev → Continuous ev.symm →
        (∀ x : K, ev (algebraMap K (FiniteCompletion K v) x) =
          algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
      ∀ S : CuspidalOperatorRealization K r', CuspidalPairPoles.IsTrivialOnSplitCentre S →
        IsKPMeticLocalComponent n S v ev →
      ∀ D : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ)),
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W)
        (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
        (τt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c hc ρ).Extension Wt),
        IsCuspidalRealizationLocalComponent S v
          (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map ev.toRingHom)) ∧
        IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v)
          (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
          (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c D
          (kpFinitePlaceCoefficientCharacter hζ v ε hε) τt τ)
    (htrace : KPCuspidalLiftedTraceIdentityStatement) : KPCuspidalGlobalCorrespondenceStatement := by
  classical
  intro K _ _ _ n _ hζ r' hr c hA hc ρ J hJ s hs hcoeff hTor _ _ hopen hloc
    ε hε e he heK ν hν hne hfin S hS hsph hmetic
  obtain ⟨V₀, hV₀⟩ := htrace K n hζ r' hr c hA hc ρ J hJ s hs hcoeff hTor hopen hloc
    ε hε e he heK ν hν hne hfin S hS hsph hmetic
  let disc := IsKPDiscreteAutomorphicRepresentation ν hν ε
  let lift := fun X v => IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S X
  suffices hh : ∀ V : Finset (HeightOneSpectrum (𝓞 K)), V₀ ⊆ V →
      ∃ X, disc X ∧ (∀ v, lift X v) ∧ ∀ Y, disc Y → (∀ v ∉ V, lift Y v) → Y = X by
    obtain ⟨X, hX, hL, hu⟩ := unique_of_large_sets disc lift V₀ hh
    refine ⟨X, hX, hL, fun Y hY hYl => ?_⟩
    obtain rfl := hu Y hY hYl
    exact ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ _ h => h⟩
  intro V hV
  let G := fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 c hc ρ).Extension
  choose D hD using fun v : V => twistedSplit hζ c hc ρ hJ s hs v.1 (hloc (.inl v.1))
  choose W gW mW τ Wt gWt mWt τt hτ ht using fun v : V =>
    hlocal K n hζ r' hr c hA hc ρ hcoeff v.1 ε hε (e v.1) (he v.1).1 (he v.1).2 (heK v.1)
      S hS (hmetic v.1) (D v)
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r' + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  let μ : ∀ v, Measure (G v) := fun _ => haar
  have htadm : ∀ v, IsAdmissible (τt v) := fun v => (ht v).2.2.2.choose
  obtain ⟨ι, X, U, gU, mU, π, hπ, hX, hspan, hsum⟩ := hV₀ V hV W τ D Wt τt
    (fun v => ⟨hτ v, hD v, ht v⟩) μ htadm
  obtain ⟨i, hi, hequiv⟩ := Character.productTraceMultiplicityOne V G μ Wt τt htadm ι U π hπ
    (fun v => (ht v).1) (fun j v => ((hX j).2.2 v).2) hsum
  refine ⟨X i, (hX i).1, fun w => ?_, fun Y hY hYl =>
    eq_of_single_span hi (hX i).1.2 hY.2 (hspan Y hY hYl)⟩
  by_cases hw : w ∈ V
  · let v : V := ⟨w, hw⟩
    obtain ⟨E⟩ := hequiv v
    exact ⟨Wt v, W v, gWt v, mWt v, gW v, mW v, τt v, τ v,
      isotypic_equiv ν hν E ((hX i).2.2 v).1, hτ v, D v, hD v, ht v⟩
  · exact (hX i).2.1 w hw

/-- Deduce the correspondence by applying product character separation on every sufficiently
large finite set of places. -/
theorem kpCuspidalGlobalCorrespondence_of_inputs :
    KPCuspidalGlobalCorrespondenceReductionStatement := by
  intro hlocal htrace
  refine kpCuspidalGlobalCorrespondence_of_restricted_local ?_ htrace
  intro K _ _ _ n _ hζ r' hr c _ hc ρ hcoeff v ε hε ev he he' heK S _
  exact hlocal K n hζ r' hr c hc ρ hcoeff v ε hε ev he he' heK S

end Langlands.KazhdanPatterson
