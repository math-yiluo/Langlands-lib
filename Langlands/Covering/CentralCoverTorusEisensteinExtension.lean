import Langlands.Covering.CentralCoverUniformGrowthCompactObservation
import Langlands.Covering.CentralCoverEisensteinCompactAverage
import Langlands.Analysis.WeakHolomorphicRemovableSingularity
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Covering.CentralCoverSmoothEisensteinStatements
import Langlands.Analysis.Meromorphic.CoordinateGluing

/-! # Compact averages of the fixed-level Eisenstein continuation

Let `c₁` continue the Eisenstein series of a section `φ`, with domain of holomorphy `D₁` and
local meromorphy in the spaces of uniform moderate growth, and let `c₂` continue the
Eisenstein series of a compact right average `A_w φ = ∫_B w(k) φ(· k) dν(k)` over a compact
subgroup `B` lying over the Iwasawa compact subgroup, with domain of holomorphy `D₂`. Then
`A_w (c₁ λ) = c₂ λ` for every `λ ∈ D₁ ∩ D₂`
(`coverRightCompactKernelAverage_continuation_eq_of_mem`).

The proof evaluates both sides at a point of the covering. Each continuous linear observation
of the local Fréchet germs of `c₁` has local scalar denominators
(`hasLocalDenominators_observation_of_frechetGerms`), both sides agree with the Eisenstein
series of `A_w φ` on a regular region, and scalar meromorphic continuation is unique
(`IsCoverMeromorphicContinuationOn.observation_eq_of_mem`).
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj ENNReal Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

section Abstract

/-- A scalar meromorphic function on `ℂⁿ` has local scalar denominators at every point. -/
theorem hasLocalDenominators_univ_of_isMeromorphicOn {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {D : Set (Fin n → ℂ)} (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D) :
    HasLocalDenominators f D univ := by
  intro s _
  obtain ⟨U, hU, hUc, hsU, q, a, hq, hqne, ha, hqa⟩ := hf.2.2.2 s
  exact ⟨U, hU, hUc.isPreconnected, hsU, q, a, mdifferentiableOn_iff_differentiableOn.mp hq,
    hqne, differentiableOn_of_isHolomorphicOn ha, fun t ht => by
      simpa only [smul_eq_mul] using hqa t ht⟩

/-- A scalar function on `ℂⁿ`, holomorphic on an open dense set `D` and with local scalar
denominators at every point, is meromorphic with domain of holomorphy `D`. -/
theorem isMeromorphicOn_of_hasLocalDenominators {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {D : Set (Fin n → ℂ)} (hDo : IsOpen D) (hDd : Dense D) (hloc : HasLocalDenominators f D univ)
    (hd : DifferentiableOn ℂ f D) : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D := by
  refine ⟨hDo, hDd, isHolomorphicOn_of_differentiableOn hd, fun s₀ => ?_⟩
  obtain ⟨W, hWo, hWc, hsW, g, h, hg, hgne, hh, hgh⟩ := hloc s₀ (mem_univ s₀)
  exact ⟨W, hWo, ⟨⟨s₀, hsW⟩, hWc⟩, hsW, g, h, mdifferentiableOn_iff_differentiableOn.mpr hg,
    hgne, isHolomorphicOn_of_differentiableOn hh, fun s hs => by
      rw [smul_eq_mul]
      exact hgh s hs⟩

/-- Let `c₁` and `c₂` continue two operations, and let `obsv` be a scalar observation of the
functions on the covering whose composite with `c₁` has local scalar denominators and is
holomorphic on the domain `D₁` in linear coordinates. If `obsv` carries the first operation to
the second one evaluated at `y` on a regular region, then `obsv (c₁ λ) = c₂ λ y` wherever both
continuations are holomorphic. -/
theorem IsCoverMeromorphicContinuationOn.observation_eq_of_mem {X : Type*} [AddCommGroup X]
    [Module ℂ X] {E : Type v} {regular : ℝ → X → Prop}
    (hmono : ∀ {R R' : ℝ} {x : X}, R ≤ R' → regular R' x → regular R x)
    (hopen : ∀ (R : ℝ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), IsOpen {s | regular R (e s)})
    (hne : ∀ (R : ℝ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X), {s | regular R (e s)}.Nonempty)
    {original₁ original₂ c₁ c₂ : X → E → ℂ} {D₁ D₂ : Set X}
    (h₁ : IsCoverMeromorphicContinuationOn regular original₁ c₁ D₁)
    (h₂ : IsCoverMeromorphicContinuationOn regular original₂ c₂ D₂)
    (obsv : (E → ℂ) → ℂ) (y : E)
    (hloc : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X),
      HasLocalDenominators (fun s => obsv (c₁ (e s))) (e ⁻¹' D₁) univ ∧
        DifferentiableOn ℂ (fun s => obsv (c₁ (e s))) (e ⁻¹' D₁))
    (horig : ∃ R : ℝ, ∀ x, regular R x → obsv (original₁ x) = original₂ x y)
    {x : X} (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂) : obsv (c₁ x) = c₂ x y := by
  obtain ⟨hm₁, R₁, hR₁⟩ := h₁
  obtain ⟨hm₂, R₂, hR₂⟩ := h₂
  obtain ⟨R₃, hR₃⟩ := horig
  have hfd : FiniteDimensional ℂ X := (hm₁ y).1
  let e : (Fin (Module.finrank ℂ X) → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  have hM₁ := (hm₁ y).2 _ e
  have hM₂ := (hm₂ y).2 _ e
  obtain ⟨hl₁, hd₁⟩ := hloc _ e
  let R := max R₁ (max R₂ R₃)
  obtain ⟨s₀, hs₀⟩ := hne R _ e
  have key := eq_of_hasLocalDenominators (Ω := univ) isOpen_univ isPreconnected_univ
    hM₁.1 hM₂.1 (hM₁.2.1.closure_eq ▸ subset_rfl) (hM₂.2.1.closure_eq ▸ subset_rfl)
    hd₁.continuousOn (differentiableOn_of_isHolomorphicOn hM₂.2.2.1).continuousOn
    hl₁ (hasLocalDenominators_univ_of_isMeromorphicOn hM₂) (mem_univ s₀)
    (eventually_of_mem ((hopen R _ e).mem_nhds hs₀) fun t ht _ _ => by
      have ht' : regular R (e t) := ht
      simp only [Function.comp_apply]
      rw [hR₁ _ (hmono (le_max_left _ _) ht'),
        hR₂ _ (hmono ((le_max_left _ _).trans (le_max_right _ _)) ht'),
        hR₃ _ (hmono ((le_max_right _ _).trans (le_max_right _ _)) ht')])
    (e.symm x) (mem_univ _)
    (by simpa only [mem_preimage, LinearEquiv.apply_symm_apply] using hx₁)
    (by simpa only [mem_preimage, LinearEquiv.apply_symm_apply] using hx₂)
  simpa only [Function.comp_apply, LinearEquiv.apply_symm_apply] using key

end Abstract

section Frechet

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G}
  {σ : rationalSubgroup F G →* E}
  {d N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth}
  {rho : MatrixRepresentation G (Fin N)} {hN : 0 < N} {hrho : IsClosedSubgroup rho}

/-- Let `c` be a family of functions on the covering, parametrized by a complex vector space
with linear coordinates `e`, which near every point of `ℂⁿ` is the value of a meromorphic germ
in a space of uniform moderate growth, with domain of holomorphy `e ⁻¹' D`. A scalar
observation of functions which is a continuous linear form on each of these spaces carries `c`
to a scalar function with local scalar denominators at every point and holomorphic on
`e ⁻¹' D`. -/
theorem hasLocalDenominators_observation_of_frechetGerms {X : Type*} [AddCommGroup X]
    [Module ℂ X] {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] X) {c : X → E → ℂ} {D : Set X}
    (hgerm : ∀ s₀ : Fin n → ℂ, ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
      ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
        ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
          let D' : Set W := {s | e s.val ∈ D}
          IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
            ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
              c (e s.val))
    (obsv : (E → ℂ) → ℂ)
    (hobs : ∀ (R : ℝ) (L : Subgroup E),
      ∃ ℓ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ,
        ∀ f, ℓ f = obsv (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f))
    (hDo : IsOpen (e ⁻¹' D)) :
    HasLocalDenominators (fun s => obsv (c (e s))) (e ⁻¹' D) univ ∧
      DifferentiableOn ℂ (fun s => obsv (c (e s))) (e ⁻¹' D) := by
  refine Langlands.Analysis.hasLocalDenominators_univ_of_forall_opens hDo fun s₀ => ?_
  obtain ⟨W, hs₀, R, L, -, f, hf, hfeq⟩ := hgerm s₀
  obtain ⟨ℓ, hℓ⟩ := hobs R L
  exact ⟨W, hs₀, Langlands.Analysis.IsMeromorphicOn.hasLocalDenominators_of_eqOn hf ℓ
    (D := e ⁻¹' D) (fun t => Iff.rfl) fun t ht => by rw [hℓ, hfeq t ht]⟩

/-- Local meromorphic germs in spaces of uniform moderate growth, with domain of holomorphy
`e ⁻¹' D`, make `e ⁻¹' D` open and dense. -/
theorem isOpen_dense_preimage_of_frechetGerms {X : Type*} [AddCommGroup X] [Module ℂ X]
    {n : ℕ} (e : (Fin n → ℂ) ≃ₗ[ℂ] X) {c : X → E → ℂ} {D : Set X}
    (hgerm : ∀ s₀ : Fin n → ℂ, ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
      ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
        ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
          let D' : Set W := {s | e s.val ∈ D}
          IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
            ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
              c (e s.val)) :
    IsOpen (e ⁻¹' D) ∧ Dense (e ⁻¹' D) := by
  refine ⟨isOpen_iff_forall_mem_open.mpr fun s hs => ?_, fun s => ?_⟩
  · obtain ⟨W, hsW, R, L, -, f, hf, -⟩ := hgerm s
    refine ⟨Subtype.val '' {t : W | e t.val ∈ D}, ?_, W.isOpen.isOpenMap_subtype_val _ hf.1,
      ⟨⟨s, hsW⟩, hs, rfl⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  · obtain ⟨W, hsW, R, L, -, f, hf, -⟩ := hgerm s
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_subtype_val
      ⟨⟨s, hsW⟩, hf.2.1 _, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact ht

/-- Local meromorphic germs in spaces of uniform moderate growth, in every linear coordinate
system, make the value of the family at each point of the covering meromorphic in coordinates,
with the same domain of holomorphy. -/
theorem isMeromorphicInCoordinatesOn_of_frechetGerms {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] {c : X → E → ℂ} {D : Set X}
    (hgerm : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] X) (s₀ : Fin n → ℂ),
      ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                c (e s.val))
    (g : E) : IsMeromorphicInCoordinatesOn (fun lam => c lam g) D := by
  refine ⟨inferInstance, fun n e => ?_⟩
  obtain ⟨hDo, hDd⟩ := isOpen_dense_preimage_of_frechetGerms e (hgerm n e)
  obtain ⟨hloc, hd⟩ := hasLocalDenominators_observation_of_frechetGerms e (hgerm n e)
    (fun u => u g) (fun R L => ⟨UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L g,
      fun f => rfl⟩) hDo
  exact isMeromorphicOn_of_hasLocalDenominators hDo hDd hloc hd

end Frechet

section Regular

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} (hπ : IsFiniteCentralCovering π)
  (hσ : IsRationalLift π σ) (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)

include hG hU hπ hσ hjU in
/-- The compact right average of a fixed-level continuation of the Eisenstein series of `φ`,
with local meromorphy in the spaces of uniform moderate growth, is the continuation of the
Eisenstein series of the average of `φ`, wherever both continuations are holomorphic. -/
theorem coverRightCompactKernelAverage_continuation_eq_of_mem {φ : E → ℂ}
    (hφc : Continuous φ) (hφinv : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hφgrowth : HasModerateGrowth rho π φ)
    {c₁ : ComplexCharacterParameter F P → E → ℂ} {D₁ : Set (ComplexCharacterParameter F P)}
    (h₁ : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
      (eisensteinSeries hK π σ φ) c₁ D₁)
    (hgerm : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (s₀ : Fin n → ℂ), ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D₁}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                c₁ (e s.val))
    (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (ν : Measure B) [IsFiniteMeasure ν] (hBK : ∀ k : B, π k ∈ K) (w : C(B, ℂ))
    {c₂ : ComplexCharacterParameter F P → E → ℂ} {D₂ : Set (ComplexCharacterParameter F P)}
    (h₂ : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
      (eisensteinSeries hK π σ (coverRightCompactKernelAverage B ν w φ)) c₂ D₂)
    {lam : ComplexCharacterParameter F P} (hlam₁ : lam ∈ D₁) (hlam₂ : lam ∈ D₂) :
    coverRightCompactKernelAverage B ν w (c₁ lam) = c₂ lam := by
  obtain ⟨R, hR, -⟩ := exists_regular_compactAverage_eisensteinSeries r hA hT hG hU hπ hσ hjU
    hK rho hφc hφinv hφgrowth
  funext y
  refine IsCoverMeromorphicContinuationOn.observation_eq_of_mem
    (fun hRR' h α hα => hRR'.trans_lt (h α hα))
    (fun R _ e => r.isOpen_regularParameter_inCoordinates hA hT R e)
    (fun R _ e => r.nonempty_regularParameter_inCoordinates hA hT R e) h₁ h₂
    (fun u => coverRightCompactKernelAverage B ν w u y) y (fun n e => ?_)
    ⟨R, fun lam hlam => congrFun (hR lam hlam B ν hBK w) y⟩ hlam₁ hlam₂
  exact hasLocalDenominators_observation_of_frechetGerms e (hgerm n e)
    (fun u => coverRightCompactKernelAverage B ν w u y) (fun R L => exists_compactAverageCLM σ hsmooth hcalc rho hN hrho R L B hπ ν w y)
    ((h₁.1 y).2 n e).1

end Regular

end Langlands.Covering.CentralCover
