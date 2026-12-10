import Langlands.Covering.CentralCoverTorusEisensteinAssembly
import Langlands.Covering.CentralCoverTorusEisensteinReduction
import Langlands.Covering.CentralCoverIntertwiningCompactAverage

/-! # Smooth torus intertwining continuation from the fixed-level and compact-finite ones

On a finite central covering, fix split torus inducing data `(H, χ)` for the source parabolic
and `(H', χ')` for the target parabolic. Suppose that the intertwining operator of every smooth
torus section `φ` has a continuation `c₁(φ)` of the kind given by the fixed-level statement:
meromorphic germs in spaces of uniform moderate growth (without left invariance), with
center-finite values and a domain of holomorphy `D₁(φ)` depending on `φ`. Suppose also that the
compact-finite torus sections have continuations with one common domain of holomorphy `D`, with
values among the smooth torus sections for `(H', χ')`. Then the smooth torus sections have
continuations with the common domain `D` and values among the smooth torus sections for
`(H', χ')` (`exists_coverTorusIntertwiningContinuation`).

The construction is the one of `exists_coverTorusEisensteinContinuation`: at `λ ∈ D` the
continued value is the unique continuous function whose isotypic averages over the preimage `B`
of the archimedean maximal compact subgroup are the continued values for the averaged sections.
Left invariance and the equivariance under `H'` pass from the averages to the function, since
right averages commute with left translations (`mem_coverSmoothTorusSections_of_forall_compactAverage`).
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

/-- Right averaging commutes with left translation. -/
theorem coverRightCompactKernelAverage_leftMul (ν : Measure B) (a : C(B, ℂ)) (u : E → ℂ)
    (y x : E) :
    coverRightCompactKernelAverage B ν a (fun g => u (y * g)) x =
      coverRightCompactKernelAverage B ν a u (y * x) := by
  unfold coverRightCompactKernelAverage
  simp only [mul_assoc]

/-- Right averaging is linear for scalar multiples. -/
theorem coverRightCompactKernelAverage_const_mul (ν : Measure B) (a : C(B, ℂ)) (u : E → ℂ)
    (z : ℂ) (x : E) :
    coverRightCompactKernelAverage B ν a (fun g => z * u g) x =
      z * coverRightCompactKernelAverage B ν a u x := by
  unfold coverRightCompactKernelAverage
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  ring

variable {F : Type u} [Field F] [NumberField F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine Q.X.left]
  [LocallyOfFiniteType Q.X.hom] {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} {π : E →* AdelicGroupPoints F G}
  {d N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth} {rho : MatrixRepresentation G (Fin N)}

/-- A continuous smooth, center-finite function of moderate growth, all of whose isotypic
averages over `B` are smooth torus sections, is a smooth torus section. -/
theorem mem_coverSmoothTorusSections_of_forall_compactAverage {Γ : Subgroup E}
    (hK : IsIwasawaCompact q K) (H : Subgroup E) (χ : H →* ℂˣ) (ν : Measure B)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure] {u : E → ℂ}
    (hu : Continuous u) (hsm : IsSmoothFunction π u) (hZ : IsCenterFinite hsmooth hcalc π u)
    (hgr : HasModerateGrowth rho π u)
    (h : ∀ i : Σ n : ℕ, {τ : B →* Matrix (Fin n) (Fin n) ℂ // Continuous τ},
      coverRightCompactKernelAverage B ν (Langlands.Archimedean.isotypicWeight i.2.1 i.2.2) u ∈
        coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ) :
    u ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ := by
  refine ⟨⟨fun y₀ hy₀ e => ?_, hsm, hZ, hgr⟩, fun h' g => ?_⟩
  · have key := eq_of_continuous_of_forall_compactAverage_isotypicWeight_eq B ν
      (u := fun g => u (y₀ * g)) (hu.comp (continuous_const.mul continuous_id)) hu fun i x => by
        rw [coverRightCompactKernelAverage_leftMul]
        exact (h i).1.1 y₀ hy₀ x
    exact congrFun key e
  · have key := eq_of_continuous_of_forall_compactAverage_isotypicWeight_eq B ν
      (u := fun g => u (h' * g))
      (u' := fun g => (χ h' : ℂ) * hK.heightPower (halfModulusParameter F Q) (π h') * u g)
      (hu.comp (continuous_const.mul continuous_id)) (continuous_const.mul hu) fun i x => by
        rw [coverRightCompactKernelAverage_leftMul, (h i).2 h' x,
          coverRightCompactKernelAverage_const_mul]
    exact congrFun key g

end Averages

section Assembly

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  [LocallyOfFiniteType P.X.hom] [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom]
  [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M} (π' : Q ⟶ M')
  (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
  (hq : IsParabolicSubgroup q) (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
  (hmul : IsIso (subgroupMultiplication l' iV)) (hw : IsWeylConjugation p l q l' w c)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} {jV : parabolicUnipotentImage F q iV →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (hjU : IsUnipotentLift π σ (parabolicUnipotentImage F p iU) jU)
  (hjV : IsUnipotentLift π σ (parabolicUnipotentImage F q iV) jV)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  (hK' : IsIwasawaCompact q K) (hmax : IsMaximalCompactSubgroup F G K)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)

include r hA hT hG hU hq hV hmul hw hπ hσ hjU hjV in
/-- The compact right average of a fixed-level continuation of the intertwining operator of `φ`,
with local meromorphy in the spaces of uniform moderate growth, is the continuation of the
intertwining operator of the average of `φ`, wherever both continuations are holomorphic. -/
theorem coverRightCompactKernelAverage_intertwiningContinuation_eq_of_mem {φ : E → ℂ}
    (hφc : Continuous φ) (hφinv : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hφgrowth : HasModerateGrowth rho π φ)
    {c₁ : ComplexCharacterParameter F P → E → ℂ} {D₁ : Set (ComplexCharacterParameter F P)}
    (h₁ : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
      (intertwiningOperator hK hK' π σ iU l iV jV c π' w φ) c₁ D₁)
    (hgerm : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (s₀ : Fin n → ℂ), ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π
              (1 : rationalSubgroup F G →* E) hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D₁}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π
                (1 : rationalSubgroup F G →* E) hN hrho R L (f s) = c₁ (e s.val))
    (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (ν : Measure B) [IsFiniteMeasure ν] (hBK : ∀ k : B, π k ∈ K) (a' : C(B, ℂ))
    {c₂ : ComplexCharacterParameter F P → E → ℂ} {D₂ : Set (ComplexCharacterParameter F P)}
    (h₂ : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
      (intertwiningOperator hK hK' π σ iU l iV jV c π' w
        (coverRightCompactKernelAverage B ν a' φ)) c₂ D₂)
    {lam : ComplexCharacterParameter F P} (hlam₁ : lam ∈ D₁) (hlam₂ : lam ∈ D₂) :
    coverRightCompactKernelAverage B ν a' (c₁ lam) = c₂ lam := by
  obtain ⟨R, hR, -⟩ := exists_regular_compactAverage_intertwiningOperator r hA hT π' hG hU hq hV
    hmul hw hπ hσ hjU hjV hK hK' rho hφc hφinv hφgrowth
  funext y
  refine IsCoverMeromorphicContinuationOn.observation_eq_of_mem
    (fun hRR' h α hα => hRR'.trans_lt (h α hα))
    (fun R _ e => r.isOpen_regularParameter_inCoordinates hA hT R e)
    (fun R _ e => r.nonempty_regularParameter_inCoordinates hA hT R e) h₁ h₂
    (fun u => coverRightCompactKernelAverage B ν a' u y) y (fun n e => ?_)
    ⟨R, fun lam hlam => congrFun (hR lam hlam B ν hBK a') y⟩ hlam₁ hlam₂
  exact hasLocalDenominators_observation_of_frechetGerms e (hgerm n e)
    (fun u => coverRightCompactKernelAverage B ν a' u y)
    (fun R L => exists_compactAverageCLM (1 : rationalSubgroup F G →* E) hsmooth hcalc rho hN
      hrho R L B hπ ν a' y)
    ((h₁.1 y).2 n e).1

include r hA hT hG hU hq hV hmul hw hπ hσ hjU hjV hmax in
/-- **Smooth torus intertwining continuation.** If the intertwining operator of every smooth
torus section has a continuation with local meromorphic germs in spaces of uniform moderate
growth and center-finite values, and the compact-finite torus sections have continuations with
one common domain of holomorphy and values among the smooth torus sections for `(H', χ')`,
then so do the smooth torus sections. -/
theorem exists_coverTorusIntertwiningContinuation (H : Subgroup E) (χ : H →* ℂˣ)
    (Γ' H' : Subgroup E) (χ' : H' →* ℂˣ)
    (hfix : ∀ φ ∈ coverSmoothTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ,
      ∃ (c₁ : ComplexCharacterParameter F P → E → ℂ) (D₁ : Set (ComplexCharacterParameter F P)),
        IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
          (intertwiningOperator hK hK' π σ iU l iV jV c π' w φ) c₁ D₁ ∧
        (∀ lam ∈ D₁, IsCenterFinite hsmooth hcalc π (c₁ lam)) ∧
        ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P) (s₀ : Fin n → ℂ),
          ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
            ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
              ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π
                  (1 : rationalSubgroup F G →* E) hN hrho R L,
                let D' : Set W := {s | e s.val ∈ D₁}
                IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
                  ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π
                    (1 : rationalSubgroup F G →* E) hN hrho R L (f s) = c₁ (e s.val))
    (hcd : CoverSmoothIntertwiningMeromorphicContinuationFor
      (coverCompactFiniteTorusSections hsmooth hcalc rho π
        (parabolicCoverSubgroup σ iU l jU) hK H χ)
      (coverSmoothTorusSections hsmooth hcalc rho π Γ' hK' H' χ')
      (r.IsRegularParameter hA hT) (intertwiningOperator hK hK' π σ iU l iV jV c π' w)) :
    CoverSmoothIntertwiningMeromorphicContinuationFor
      (coverSmoothTorusSections hsmooth hcalc rho π (parabolicCoverSubgroup σ iU l jU) hK H χ)
      (coverSmoothTorusSections hsmooth hcalc rho π Γ' hK' H' χ')
      (r.IsRegularParameter hA hT) (intertwiningOperator hK hK' π σ iU l iV jV c π' w) := by
  classical
  obtain ⟨M₂, D₂, h₂⟩ := hcd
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
          M₂ (coverRightCompactKernelAverage B ν (wt i) φ) lam x then h.choose else 0
  have hext : ∀ (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (u : E → ℂ), Continuous u →
      (∀ (i : I) (x : E), coverRightCompactKernelAverage B ν (wt i) u x =
        M₂ (coverRightCompactKernelAverage B ν (wt i) φ) lam x) → ext φ lam = u := by
    intro φ lam u hu hAu
    have h : ∃ u : E → ℂ, Continuous u ∧ ∀ (i : I) (x : E),
        coverRightCompactKernelAverage B ν (wt i) u x =
          M₂ (coverRightCompactKernelAverage B ν (wt i) φ) lam x := ⟨u, hu, hAu⟩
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
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π
              (1 : rationalSubgroup F G →* E) hN hrho R L,
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f {s | e s.val ∈ D₂} ∧
            (∀ s : W, e s.val ∈ D₂ →
              UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π
                (1 : rationalSubgroup F G →* E) hN hrho R L (f s) = E' φ (e s.val)) ∧
            (∀ s : W, e s.val ∈ D₁ φ → e s.val ∈ D₂ →
              UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π
                (1 : rationalSubgroup F G →* E) hN hrho R L (f s) = c₁ φ (e s.val)) ∧
            ∀ s : W, e s.val ∈ D₂ → ∀ (i : I) (x : E),
              coverRightCompactKernelAverage B ν (wt i)
                (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π
                  (1 : rationalSubgroup F G →* E) hN hrho R L (f s)) x =
                M₂ (coverRightCompactKernelAverage B ν (wt i) φ) (e s.val) x := by
    intro n e s₀
    obtain ⟨W, hs₀W, R, L, hL, f₁, hf₁, hf₁eq⟩ := hgerm₁ φ hφ n e s₀
    choose obs hobs using fun j : I × E =>
      exists_compactAverageCLM (1 : rationalSubgroup F G →* E) hsmooth hcalc rho hN hrho R L B
        hπ ν (wt j.1) j.2
    have hsep : ∀ w' : UniformGrowthFrechetSpace hsmooth hcalc rho π
        (1 : rationalSubgroup F G →* E) hN hrho R L, (∀ j, obs j w' = 0) → w' = 0 :=
      fun w' hw' => eq_zero_of_forall_compactAverage_isotypicWeight_eq_zero
        (1 : rationalSubgroup F G →* E) hsmooth hcalc rho hN hrho R L B ν w'
          fun m τ hτc _ _ x => by
            rw [← hobs (⟨m, τ, hτc⟩, x)]
            exact hw' _
    have hmer₂ : ∀ (i : I) (x : E), IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ)
        ((fun lam => M₂ (coverRightCompactKernelAverage B ν (wt i) φ) lam x) ∘ e) (e ⁻¹' D₂) :=
      fun i x => (((h₂ _ (hAcf φ hφ i)).1.1 x).2 n e)
    obtain ⟨hΩo, hΩd, -, -⟩ := hmer₂ ⟨1, 1, continuous_const⟩ 1
    obtain ⟨f', hf', hf'obs, hf'f⟩ :=
      Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations
        (coverUniformGrowthTaylor F G E hsmooth hcalc rho hN hrho π
          (1 : rationalSubgroup F G →* E) R L hπ hL) obs hsep hf₁
        hΩo hΩd (Φ := fun s j => M₂ (coverRightCompactKernelAverage B ν (wt j.1) φ) (e s) j.2)
        (fun j => differentiableOn_of_isHolomorphicOn (hmer₂ j.1 j.2).2.2.1)
        (fun t ht ht₂ j => by
          rw [hobs, hf₁eq t ht]
          exact congrFun (coverRightCompactKernelAverage_intertwiningContinuation_eq_of_mem r hA
            hT π' hG hU hq hV hmul hw hπ hσ hjU hjV hK hK' hsmooth hcalc rho hN hrho hφc hφinv
            hφgrowth (h₁ φ hφ) (hgerm₁ φ hφ) B ν hBK (wt j.1) (h₂ _ (hAcf φ hφ j.1)).1 ht
            ht₂) j.2)
    have havg : ∀ s : W, e s.val ∈ D₂ → ∀ (i : I) (x : E),
        coverRightCompactKernelAverage B ν (wt i)
          (UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π
            (1 : rationalSubgroup F G →* E) hN hrho R L (f' s)) x =
          M₂ (coverRightCompactKernelAverage B ν (wt i) φ) (e s.val) x := fun s hs i x => by
      rw [← hobs (i, x)]
      exact hf'obs s hs (i, x)
    have hval : ∀ s : W, e s.val ∈ D₂ →
        UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π (1 : rationalSubgroup F G →* E) hN
          hrho R L (f' s) = E' φ (e s.val) := by
      intro s hs
      simp only [E', hs, ↓reduceIte]
      exact (hext φ _ _ (f' s).property.2.1 (havg s hs)).symm
    refine ⟨W, hs₀W, R, L, hL, f', hf', hval, fun s hs₁ hs₂ => ?_, havg⟩
    rw [hf'f s hs₁ hs₂, hf₁eq s hs₁]
  have hgerm : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
      (s₀ : Fin n → ℂ), ∃ W : TopologicalSpace.Opens (Fin n → ℂ), s₀ ∈ W ∧
        ∃ (R : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧
          ∃ f : W → UniformGrowthFrechetSpace hsmooth hcalc rho π
              (1 : rationalSubgroup F G →* E) hN hrho R L,
            let D' : Set W := {s | e s.val ∈ D₂}
            IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D' ∧
              ∀ s ∈ D', UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π
                (1 : rationalSubgroup F G →* E) hN hrho R L (f s) = E' φ (e s.val) := by
    intro n e s₀
    obtain ⟨W, hs₀W, R, L, hL, f, hf, hval, -, -⟩ := hlocal n e s₀
    exact ⟨W, hs₀W, R, L, hL, f, hf, hval⟩
  have hfd : FiniteDimensional ℂ (ComplexCharacterParameter F P) := ((h₁ φ hφ).1 1).1
  obtain ⟨n, ⟨e⟩⟩ := exists_complexParameterEquiv hG r.isCompatible.parabolic
  obtain ⟨-, R₁, hR₁⟩ := h₁ φ hφ
  obtain ⟨Re, -, hRe⟩ := exists_regular_compactAverage_intertwiningOperator r hA hT π' hG hU hq hV
    hmul hw hπ hσ hjU hjV hK hK' rho hφc hφinv hφgrowth
  -- center-finiteness on `D₁ ∩ D₂`, then on `D₂`
  have hZ₁' : ∀ lam ∈ D₁ φ, lam ∈ D₂ → IsCenterFinite hsmooth hcalc π (E' φ lam) := by
    intro lam hlam₁ hlam₂
    obtain ⟨W, hs₀W, R, L, -, f, -, hval, hval₁, -⟩ := hlocal n e (e.symm lam)
    have h1 := hval ⟨e.symm lam, hs₀W⟩
      (by simpa only [LinearEquiv.apply_symm_apply] using hlam₂)
    have h2 := hval₁ ⟨e.symm lam, hs₀W⟩
      (by simpa only [LinearEquiv.apply_symm_apply] using hlam₁)
      (by simpa only [LinearEquiv.apply_symm_apply] using hlam₂)
    simp only [LinearEquiv.apply_symm_apply] at h1 h2
    rw [← h1, h2]
    exact hZ₁ φ hφ lam hlam₁
  have hZ := forall_isCenterFinite_of_frechetGerms hcalc rho (1 : rationalSubgroup F G →* E) hN
    hrho hπ hgerm ((h₁ φ hφ).1 1).isOpenDenseInCoordinates hZ₁'
  refine ⟨⟨isMeromorphicInCoordinatesOn_of_frechetGerms hgerm, max R₁ Re, fun lam hlam => ?_⟩,
    fun lam hlam => ?_⟩
  · -- agreement with the intertwining operator in the regular region
    by_cases hlam₂ : lam ∈ D₂
    swap
    · simp only [E', hlam₂, ↓reduceIte]
      exact hR₁ lam (hmono (le_max_left _ _) hlam)
    funext g
    obtain ⟨W, hs₀W, R, L, -, f, hf, hval, hval₁, -⟩ := hlocal n e (e.symm lam)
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
      (f := fun t => UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π
        (1 : rationalSubgroup F G →* E) hN hrho R L g (f t))
      (g := fun t => intertwiningOperator hK hK' π σ iU l iV jV c π' w φ (e t.val) g)
      (fun t ht => by
        simp only [UniformGrowthFrechetSpace.evalCLM_apply]
        rw [hval₁ t ht.1 ht.2.1, hR₁ _ (hmono (le_max_left _ _) ht.2.2)])
      (((hf.2.2.1 (UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π
        (1 : rationalSubgroup F G →* E) hN hrho R L g)).continuousOn).mono fun t ht => ht.1)
      ((hRe n e g).comp continuous_subtype_val.continuousOn
        fun t ht => hmono (le_max_right _ _) ht.2)
      inter_subset_right hcl ht₀
    have h1 := hval ⟨e.symm lam, hs₀W⟩ ht₀.1
    simp only [UniformGrowthFrechetSpace.evalCLM_apply, LinearEquiv.apply_symm_apply] at h1 key
    rw [← h1]
    exact key
  · -- values at `D₂` are smooth torus sections for `(H', χ')`
    obtain ⟨W, hs₀W, R, L, hL, f, -, hval, -, havg⟩ := hlocal n e (e.symm lam)
    have hlamW : e (⟨e.symm lam, hs₀W⟩ : W).val ∈ D₂ := by
      simpa only [LinearEquiv.apply_symm_apply] using hlam
    have h1 := hval ⟨e.symm lam, hs₀W⟩ hlamW
    have h2 := havg ⟨e.symm lam, hs₀W⟩ hlamW
    simp only [LinearEquiv.apply_symm_apply] at h1 h2
    have hZw := hZ lam hlam
    rw [← h1] at hZw ⊢
    refine mem_coverSmoothTorusSections_of_forall_compactAverage B hK' H' χ' ν
      (f _).property.2.1
      (UniformGrowthFrechetSpace.isSmoothFunction_toFun hcalc rho _ hN hrho R L hL _) hZw
      (UniformGrowthFrechetSpace.hasModerateGrowth_toFun hcalc rho _ hN hrho R L _) fun i => ?_
    rw [show coverRightCompactKernelAverage B ν (Langlands.Archimedean.isotypicWeight i.2.1 i.2.2)
        _ = _ from funext (h2 i)]
    exact (h₂ _ (hAcf φ hφ i)).2 lam hlam

end Assembly

end Langlands.Covering.CentralCover
