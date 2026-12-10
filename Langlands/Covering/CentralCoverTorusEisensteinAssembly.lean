import Langlands.Covering.CentralCoverTorusEisensteinExtension
import Langlands.Covering.CentralCoverCompactAverageSmooth
import Langlands.Covering.CentralCoverTorusCommonDomainStatement
import Langlands.Covering.CentralCoverCompactProfiles
import Langlands.Covering.CentralCoverUniformGrowthTaylor
import Langlands.Covering.CentralCoverRationalQuotient
import Langlands.Global.AdelicMaximalCompactFactors

/-! # Smooth torus Eisenstein continuation from the fixed-level and compact-finite ones

On a finite central covering, fix split torus inducing data `(H, χ)`. Suppose that the
Eisenstein series of every smooth torus section `φ` has a continuation `c₁(φ)` of the kind given
by the fixed-level theorem: meromorphic germs in spaces of uniform moderate growth, with
center-finite values and a domain of holomorphy `D₁(φ)` depending on `φ`. Suppose also that the
compact-finite torus sections have continuations with one common domain of holomorphy `D`.
Then the smooth torus sections have continuations with the common domain `D`
(`exists_coverTorusEisensteinContinuation`).

At `λ ∈ D` the continued value is the unique continuous function whose isotypic averages over
the preimage `B` of the archimedean maximal compact subgroup are the continued values for the
averaged sections. Near any parameter, it is obtained from the germ of `c₁(φ)` by enlarging the
domain of holomorphy from `D₁(φ)` to `D`
(`Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations`), the isotypic
averages being continuous linear forms which separate points.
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

section Averages

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

/-- Compact right averaging is additive on continuous functions. -/
theorem coverRightCompactKernelAverage_sub (ν : Measure B) [IsFiniteMeasure ν] (a : C(B, ℂ))
    {u u' : E → ℂ} (hu : Continuous u) (hu' : Continuous u') (x : E) :
    coverRightCompactKernelAverage B ν a (u - u') x =
      coverRightCompactKernelAverage B ν a u x - coverRightCompactKernelAverage B ν a u' x := by
  have hint {v : E → ℂ} (hv : Continuous v) : Integrable (fun k : B => a k * v (x * k)) ν :=
    (a.continuous.mul (hv.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold coverRightCompactKernelAverage
  simp only [Pi.sub_apply, mul_sub]
  exact integral_sub (hint hu) (hint hu')

/-- A continuous function on the covering is determined by its averages against the isotypic
weights of the continuous matrix representations of `B`, for a left-invariant open-positive
probability measure on `B`. -/
theorem eq_of_continuous_of_forall_compactAverage_isotypicWeight_eq (ν : Measure B)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure] {u u' : E → ℂ}
    (hu : Continuous u) (hu' : Continuous u')
    (h : ∀ (i : Σ n : ℕ, {τ : B →* Matrix (Fin n) (Fin n) ℂ // Continuous τ}) (x : E),
      coverRightCompactKernelAverage B ν (Langlands.Archimedean.isotypicWeight i.2.1 i.2.2) u x =
        coverRightCompactKernelAverage B ν (Langlands.Archimedean.isotypicWeight i.2.1 i.2.2) u' x) :
    u = u' :=
  sub_eq_zero.mp (eq_zero_of_continuous_of_forall_compactAverage_isotypicWeight_eq_zero B ν
    (hu.sub hu') fun n τ hτc _ _ x => by
      rw [coverRightCompactKernelAverage_sub B ν _ hu hu', h ⟨n, τ, hτc⟩ x, sub_self])

end Averages

section Assembly

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  [LocallyOfFiniteType P.X.hom]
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
  (hmax : IsMaximalCompactSubgroup F G K)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (H : Subgroup E) (χ : H →* ℂˣ)

include hG hU hπ hσ hjU hmax in
/-- **Smooth torus Eisenstein continuation.** If the Eisenstein series of every smooth torus
section has a continuation with local meromorphic germs in spaces of uniform moderate growth
and center-finite values, and the compact-finite torus sections have continuations with one
common domain of holomorphy `D`, then the smooth torus sections have continuations with the
domain of holomorphy `D`, with local meromorphic germs in spaces of uniform moderate growth,
with values at `D` in such spaces, and with center-finite values on the intersection of `D`
with a set open and dense in coordinates. -/
theorem exists_coverTorusEisensteinContinuation
    (hfix : ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ,
      ∃ (c₁ : ComplexCharacterParameter F P → E → ℂ) (D₁ : Set (ComplexCharacterParameter F P)),
        IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
          (eisensteinSeries hK π σ φ) c₁ D₁ ∧
        (∀ lam ∈ D₁, IsCenterFinite hsmooth hcalc π (c₁ lam)) ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
            ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
              ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
                let D' : Set W := {s | e s.val ∈ D₁}
                IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                  ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
                    (f s) = c₁ (e s.val))
    (hcd : CoverSmoothEisensteinMeromorphicContinuationFor hsmooth hcalc rho hN hrho π σ hK
      (r.IsRegularParameter hA hT)
      (coverCompactFiniteTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ)) :
    ∃ (E' : (E → ℂ) → ComplexCharacterParameter F P → E → ℂ)
      (D : Set (ComplexCharacterParameter F P)),
      ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π
          (parabolicCoverSubgroup σ iU l jU) hK H χ,
        IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
          (eisensteinSeries hK π σ φ) (E' φ) D ∧
        (∀ lam ∈ D, ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ w : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L w = E' φ lam) ∧
        (∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
            ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
              ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
                let D' : Set W := {s | e s.val ∈ D}
                IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                  ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
                    (f s) = E' φ (e s.val)) ∧
        ∃ D₁ : Set (ComplexCharacterParameter F P), IsOpenDenseInCoordinates D₁ ∧
          ∀ lam ∈ D₁, lam ∈ D → IsCenterFinite hsmooth hcalc π (E' φ lam) := by
  classical
  obtain ⟨E₂, D₂, h₂⟩ := hcd
  choose! c₁ D₁ h₁ hZ₁ hgerm₁ using hfix
  have hmono : ∀ {R R' : ℝ} {x : ComplexCharacterParameter F P}, R ≤ R' →
      r.IsRegularParameter hA hT R' x → r.IsRegularParameter hA hT R x :=
    fun hRR' h α hα => hRR'.trans_lt (h α hα)
  -- The preimage of the archimedean maximal compact subgroup, with a Haar probability measure.
  let B := infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom)
  have : T2Space E := hπ.t2Space
  have : CompactSpace B := isCompact_iff_compactSpace.mp
    (isCompact_infiniteSubgroupPreimage _ hπ hmax.isMaximalCompact_comap_ofInfinite.1)
  let : MeasurableSpace B := borel B
  have : BorelSpace B := ⟨rfl⟩
  let ν : Measure B := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts B))⟩
  have hBK : ∀ k : B, π k ∈ K := by
    rintro ⟨k, y, hy, hyk⟩
    change π k ∈ K
    rw [← hyk]
    exact hy
  let I := Σ n : ℕ, {τ : B →* Matrix (Fin n) (Fin n) ℂ // Continuous τ}
  let wt : I → C(B, ℂ) := fun i => Langlands.Archimedean.isotypicWeight i.2.1 i.2.2
  have hAcf : ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π
      (parabolicCoverSubgroup σ iU l jU) hK H χ, ∀ i : I,
      coverRightCompactKernelAverage B ν (wt i) φ ∈ coverCompactFiniteTorusSections hsmooth hcalc
        rho π (parabolicCoverSubgroup σ iU l jU) hK H χ := fun φ hφ i =>
    coverRightCompactKernelAverage_mem_coverCompactFiniteTorusSections hπ hsmooth hcalc hG rho _
      hK H χ ν i.2.1 i.2.2 hφ
  -- The continued value at a point of `D₂`, characterized by its isotypic averages.
  let ext : (E → ℂ) → ComplexCharacterParameter F P → E → ℂ := fun φ lam =>
    if h : ∃ u : E → ℂ, Continuous u ∧ ∀ (i : I) (x : E),
        coverRightCompactKernelAverage B ν (wt i) u x =
          E₂ (coverRightCompactKernelAverage B ν (wt i) φ) lam x then h.choose else 0
  have hext : ∀ (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (u : E → ℂ), Continuous u →
      (∀ (i : I) (x : E), coverRightCompactKernelAverage B ν (wt i) u x =
        E₂ (coverRightCompactKernelAverage B ν (wt i) φ) lam x) → ext φ lam = u := by
    intro φ lam u hu hAu
    have h : ∃ u : E → ℂ, Continuous u ∧ ∀ (i : I) (x : E),
        coverRightCompactKernelAverage B ν (wt i) u x =
          E₂ (coverRightCompactKernelAverage B ν (wt i) φ) lam x := ⟨u, hu, hAu⟩
    simp only [ext, h, ↓reduceDIte]
    exact eq_of_continuous_of_forall_compactAverage_isotypicWeight_eq B ν h.choose_spec.1 hu
      fun i x => by rw [h.choose_spec.2 i x, hAu i x]
  let E' : (E → ℂ) → ComplexCharacterParameter F P → E → ℂ := fun φ lam =>
    if lam ∈ D₂ then ext φ lam else c₁ φ lam
  refine ⟨E', D₂, fun φ hφ => ?_⟩
  have hφc : Continuous φ := hφ.1.2.1.1
  have hφinv := hφ.1.1
  have hφgrowth := hφ.1.2.2.2
  -- Local germs of the extended continuation, by enlarging the domain of holomorphy.
  have hlocal : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (s₀ : Fin n → ℂ), ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f {s | e s.val ∈ D₂} ∧
            (∀ s : W, e s.val ∈ D₂ →
              UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                E' φ (e s.val)) ∧
            ∀ s : W, e s.val ∈ D₁ φ → e s.val ∈ D₂ →
              UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f s) =
                c₁ φ (e s.val) := by
    intro n e s₀
    obtain ⟨W, hs₀W, R, L, hL, f₁, hf₁, hf₁eq⟩ := hgerm₁ φ hφ n e s₀
    choose obs hobs using fun j : I × E =>
      exists_compactAverageCLM σ hsmooth hcalc rho hN hrho R L B hπ ν (wt j.1) j.2
    have hsep : ∀ w : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
        (∀ j, obs j w = 0) → w = 0 := fun w hw =>
      eq_zero_of_forall_compactAverage_isotypicWeight_eq_zero σ hsmooth hcalc rho hN hrho R L B
        ν w fun m τ hτc _ _ x => by
          rw [← hobs (⟨m, τ, hτc⟩, x)]
          exact hw _
    have hmer₂ : ∀ (i : I) (x : E), IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ)
        ((fun lam => E₂ (coverRightCompactKernelAverage B ν (wt i) φ) lam x) ∘ e) (e ⁻¹' D₂) :=
      fun i x => ((h₂ _ (hAcf φ hφ i)).1.1 x).2 n e
    obtain ⟨hΩo, hΩd, -, -⟩ := hmer₂ ⟨1, 1, continuous_const⟩ 1
    obtain ⟨f', hf', hf'obs, hf'f⟩ :=
      Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations
        (coverUniformGrowthTaylor F G E hsmooth hcalc rho hN hrho π σ R L hπ hL) obs hsep hf₁
        hΩo hΩd (Φ := fun s j => E₂ (coverRightCompactKernelAverage B ν (wt j.1) φ) (e s) j.2)
        (fun j => differentiableOn_of_isHolomorphicOn (hmer₂ j.1 j.2).2.2.1)
        (fun t ht ht₂ j => by
          rw [hobs, hf₁eq t ht]
          exact congrFun (coverRightCompactKernelAverage_continuation_eq_of_mem r hA hT hG hU hπ
            hσ hjU hK hsmooth hcalc rho hN hrho hφc hφinv hφgrowth (h₁ φ hφ) (hgerm₁ φ hφ) B ν
            hBK (wt j.1) (h₂ _ (hAcf φ hφ j.1)).1 ht ht₂) j.2)
    have hval : ∀ s : W, e s.val ∈ D₂ →
        UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f' s) =
          E' φ (e s.val) := by
      intro s hs
      simp only [E', hs, ↓reduceIte]
      have hcont : Continuous
          (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (f' s)) :=
        (f' s).property.2.1
      exact (hext φ _ _ hcont fun i x => by
        rw [← hobs (i, x)]
        exact hf'obs s hs (i, x)).symm
    refine ⟨W, hs₀W, R, L, hL, f', hf', hval, fun s hs₁ hs₂ => ?_⟩
    rw [hf'f s hs₁ hs₂, hf₁eq s hs₁]
  have hfd : FiniteDimensional ℂ (ComplexCharacterParameter F P) := ((h₁ φ hφ).1 1).1
  have hgerm : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (s₀ : Fin n → ℂ), ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D₂}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
                (f s) = E' φ (e s.val) := by
    intro n e s₀
    obtain ⟨W, hs₀W, R, L, hL, f, hf, hval, -⟩ := hlocal n e s₀
    exact ⟨W, hs₀W, R, L, hL, f, hf, hval⟩
  obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  obtain ⟨-, R₁, hR₁⟩ := h₁ φ hφ
  obtain ⟨Re, hRe⟩ := exists_regular_differentiableOn_eisensteinSeries r hA hT hG hU hπ hσ hjU
    hK rho hφinv hφgrowth
  refine ⟨⟨isMeromorphicInCoordinatesOn_of_frechetGerms hgerm, max R₁ Re, fun lam hlam => ?_⟩,
    fun lam hlam => ?_, hgerm, D₁ φ, ((h₁ φ hφ).1 1).isOpenDenseInCoordinates,
    fun lam hlam₁ hlam₂ => ?_⟩
  · -- agreement with the Eisenstein series in the regular region
    by_cases hlam₂ : lam ∈ D₂
    swap
    · simp only [E', hlam₂, ↓reduceIte]
      exact hR₁ lam (hmono (le_max_left _ _) hlam)
    funext g
    obtain ⟨W, hs₀W, R, L, -, f, hf, hval, hval₁⟩ := hlocal n e (e.symm lam)
    let T : Set W := {t | e t.val ∈ D₂ ∧ r.IsRegularParameter hA hT (max R₁ Re) (e t.val)}
    have hTo : IsOpen T := hf.1.inter
      ((r.isOpen_regularParameter_inCoordinates hA hT _ e).preimage continuous_subtype_val)
    have hD₁d : Dense {t : W | e t.val ∈ D₁ φ} :=
      (isOpen_dense_preimage_of_frechetGerms e (hgerm₁ φ hφ n e)).2.preimage
        W.isOpen.isOpenMap_subtype_val
    have hcl : T ⊆ closure ({t : W | e t.val ∈ D₁ φ} ∩ T) := fun t ht => by
      have h := hTo.inter_closure ⟨ht, hD₁d t⟩
      rwa [inter_comm] at h
    have ht₀ : (⟨e.symm lam, hs₀W⟩ : W) ∈ T := by
      refine ⟨by simpa only [LinearEquiv.apply_symm_apply] using hlam₂, ?_⟩
      simpa only [LinearEquiv.apply_symm_apply] using hlam
    have key := EqOn.of_subset_closure (s := {t : W | e t.val ∈ D₁ φ} ∩ T) (t := T)
      (f := fun t => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L g (f t))
      (g := fun t => eisensteinSeries hK π σ φ (e t.val) g)
      (fun t ht => by
        simp only [UniformGrowthFrechetSpace.evalCLM_apply]
        rw [hval₁ t ht.1 ht.2.1, hR₁ _ (hmono (le_max_left _ _) ht.2.2)])
      (((hf.2.2.1 (UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L g)).continuousOn).mono
        fun t ht => ht.1)
      ((hRe n e g).continuousOn.comp continuous_subtype_val.continuousOn
        fun t ht => hmono (le_max_right _ _) ht.2)
      inter_subset_right hcl ht₀
    have h1 := hval ⟨e.symm lam, hs₀W⟩ ht₀.1
    simp only [UniformGrowthFrechetSpace.evalCLM_apply, LinearEquiv.apply_symm_apply] at h1 key
    rw [← h1]
    exact key
  · -- values at `D₂` lie in spaces of uniform moderate growth
    obtain ⟨W, hs₀W, R, L, hL, f, -, hval, -⟩ := hlocal n e (e.symm lam)
    refine ⟨R, L, hL, f ⟨e.symm lam, hs₀W⟩, ?_⟩
    simpa only [LinearEquiv.apply_symm_apply] using
      hval ⟨e.symm lam, hs₀W⟩ (by simpa only [LinearEquiv.apply_symm_apply] using hlam)
  · -- center-finiteness on `D₁ ∩ D₂`
    obtain ⟨W, hs₀W, R, L, -, f, -, hval, hval₁⟩ := hlocal n e (e.symm lam)
    have h1 := hval ⟨e.symm lam, hs₀W⟩
      (by simpa only [LinearEquiv.apply_symm_apply] using hlam₂)
    have h2 := hval₁ ⟨e.symm lam, hs₀W⟩
      (by simpa only [LinearEquiv.apply_symm_apply] using hlam₁)
      (by simpa only [LinearEquiv.apply_symm_apply] using hlam₂)
    simp only [LinearEquiv.apply_symm_apply] at h1 h2
    rw [← h1, h2]
    exact hZ₁ φ hφ lam hlam₁

end Assembly

end Langlands.Covering.CentralCover
