import Langlands.Analysis.CompactCoordinateHolomorphy
import Langlands.Analysis.SeveralComplex.Hartogs.Basic
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatDerivativeContinuity
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningRegularCocycle

/-! Holomorphy of successive normalized flat values on the common strip. -/

noncomputable section

open Filter MeasureTheory NumberField Set TopologicalSpace Topology
open scoped Classical ContDiff Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Analysis Langlands.Global.ArchimedeanGL
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω₀ ω₁ : kpPowerCenterPreimage D c →* ℂˣ} {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "M" => ArchimedeanMatrix K r
local notation "V" => (Fin r → ℂ)
local notation "hp" => kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
local notation "W" => Equiv.Perm (Fin r)
local notation "sectionLevel" character:arg L:arg =>
  kpSectionsAtLevel (D := D) (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
    («ω» := character) L
local notation "derivativeTopology" character:arg L:arg d:arg C:arg => kpSectionDerivativeTopology
  (D := D) (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ) («ω» := character) L d C

private abbrev sourceStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

private abbrev commonStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) (b : Equiv.Perm (Fin r)) :
    Set (Fin r → ℂ) := sourceStrip n l ∩ kpWeylParameter b ⁻¹' sourceStrip n (fun i => l (b⁻¹ i))

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω₀) (hl : IsKPEisensteinExponent D c ω₀ l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω₀ i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

private theorem differentiable_weylParameter (w : W) :
    Differentiable ℂ (kpWeylParameter w) :=
  differentiable_pi.mpr fun i => differentiable_apply (w⁻¹ i)

set_option maxHeartbeats 1400000 in
include hN hμ hω hl hχ hχinv hΛ in
/-- Along a holomorphic parameter curve, the compact derivative coordinates of
an untwisted normalized flat value are holomorphic in the supremum norm. -/
theorem IsKPNormalizedIntertwiningFamily.differentiableOn_kpNormalizedFlatDerivative
    (w : W) {f : E → ℂ} (hf : f ∈ S ω₀)
    (Q : Compacts V) (hQ : (Q : Set V) ⊆ sourceStrip n l)
    (hsec : ∀ ν : Q, kpNormalizedFlatSection D N w (flatBorelFamily P f) (ν : V) ∈ S ω₁)
    (d : EnvelopingAlgebra K r) (C : Compacts E) (q : ℂ → Q) {U : Set ℂ} (hU : IsOpen U)
    (hq : DifferentiableOn ℂ (fun z => (q z : V)) U) :
    letI := D.adelic_isTopologicalGroup hOpen
    DifferentiableOn ℂ (fun z => compactEnvelopingCoordinate hp
      (hsec (q z)).1.2.1 (hsec (q z)).1.2.2.1 d C) U := by
  let := D.adelic_isTopologicalGroup hOpen
  let φ (ν : Q) := kpNormalizedFlatSection D N w (flatBorelFamily P f) (ν : V)
  have hφ (ν : Q) : IsArchimedeanSmooth P (φ ν) := (hsec ν).1.2.1
  have hqC : ContinuousOn q U := IsEmbedding.subtypeVal.continuousOn_iff.mpr hq.continuousOn
  have hcont := hN.continuous_kpNormalizedFlatDerivative hμ hω hl hχ hχinv hΛ w hf Q hQ hsec d C
  refine differentiableOn_continuousMap_of_apply U hU _ (hcont.comp_continuousOn hqC) ?_
  intro g
  obtain ⟨s, lift, hs, hs1, hsu, hLift, hLift1, hProj⟩ :=
    exists_kpArchimedeanUnitLift D hOpen hπ
  obtain ⟨H, hH, hHval⟩ := hN.exists_smooth_normalizedFlatChartModel hμ hω hl hχ hχinv hΛ
    w hf hs hs1 hsu hLift hLift1 hProj Q hQ g.val
  let T := holomorphicPullbackSubmodule q U
  have hHT (x : M) (hx : x ∈ s) : H x ∈ T := by
    change DifferentiableOn ℂ (fun z => H x (q z)) U
    have hflat := (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hf
      (isFlatBorelFamily_flatBorelFamily P f) (g.val * lift x)).comp hq
        (fun z _ => hQ (q z).property)
    have hheight : Differentiable ℂ (fun ν : V =>
        borelIwasawaHeightCharacter (-kpWeylParameter w ν) (P (g.val * lift x))) := by
      let t := (exists_isBorelIwasawaDiagonal (P (g.val * lift x))).choose
      have ht := (exists_isBorelIwasawaDiagonal (P (g.val * lift x))).choose_spec
      simp only [borelIwasawaHeightCharacter_eq_borelHeightCharacter _ ht]
      exact (differentiable_borelHeightCharacter t).comp (differentiable_weylParameter w).neg
    refine ((hheight.comp_differentiableOn hq).mul hflat).congr fun z _ => ?_
    rw [hHval x hx (q z), kpNormalizedFlatSection, flatBorelFamily_eq_borelIwasawaHeightCharacter]
    rfl
  let H₀ (x : M) : T := if hx : x ∈ s then ⟨H x, hHT x hx⟩ else 0
  have hH₀val (x : M) (hx : x ∈ s) : (H₀ x).val = H x := by
    simp only [H₀, dite_eq_left hx]
  let e := (Module.finBasis ℝ M).equivFun.toContinuousLinearEquiv
  have hsmall : ContDiffOn ℝ ∞ (H₀ ∘ e.symm) (e.symm ⁻¹' s) :=
    contDiffOn_infty_of_closedSubmodule (p := T.restrictScalars ℝ) (f := H₀ ∘ e.symm)
      (isClosed_holomorphicPullbackSubmodule q hU) (hs.preimage e.symm.continuous)
      ((hH.congr hH₀val).comp e.symm.contDiff.contDiffOn fun _ hx => hx)
  have hH₀ : ContDiffOn ℝ ∞ H₀ s := by
    refine (hsmall.comp e.contDiff.contDiffOn (fun x hx => ?_)).congr (fun x _ => ?_)
    · change e.symm (e x) ∈ s
      simpa only [e.symm_apply_apply] using hx
    · simp only [Function.comp_apply, e.symm_apply_apply]
  obtain ⟨G, _, hGval⟩ := archimedeanParameterEnvelopingModels (K := K) (r := r)
    (univ : Set ℝ) s isOpen_univ hs (fun z : ℝ × M => H₀ z.2)
    (hH₀.comp contDiff_snd.contDiffOn fun _ hz => hz.2) d
  let y : ArchimedeanGL K r := 1
  have hy : (y : M) ∈ s := hs1
  have hcurve : DifferentiableOn ℂ (fun z => (G (0, (y : M))).val (q z)) U :=
    (G (0, (y : M))).property
  refine hcurve.congr fun z _ => ?_
  obtain ⟨ψ, hψ, hψD⟩ :=
    exists_chartGerm_of_isArchimedeanSmooth D hOpen hπ (hφ (q z)) hs hLift hProj g.val y hy
  let eval : T →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ (q z)).comp T.subtypeL
  have hgerm : (fun x => eval (H₀ x)) =ᶠ[𝓝 (y : M)] coordinateExtension K r ψ := by
    filter_upwards [hs.mem_nhds hy, hψ] with x hx hxψ
    change (H₀ x).val (q z) = coordinateExtension K r ψ x
    rw [hH₀val x hx, hHval x hx (q z)]
    exact hxψ
  have hval := hGval 0 (mem_univ _) y hy eval ψ hgerm
  change (G (0, (y : M))).val (q z) = coordinateExtension K r (envelopingAction K r d ψ) (y : M)
    at hval
  change envelopingDerivative P d (φ (q z)) g.val = (G (0, (y : M))).val (q z)
  rw [hval, ← hψD d, show (y : M) = 1 from rfl, hLift1, mul_one]

include hOpen hπ hA hσ

/-- Successive normalized flat values are holomorphic along parameter curves
in the intersection of the source and Weyl-conjugate strips. -/
def KPNormalizedFlatCompositionHolomorphyStatement : Prop :=
  have := ‹Finite A›;
  ∀ (a b : W), IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K b)) ω₀ ω₁ →
    ∀ {f : E → ℂ}, f ∈ S ω₀ → ∀ {F : V → E → ℂ}, IsFlatBorelFamily P f F →
    (∀ ν ∈ sourceStrip n l, kpNormalizedFlatSection D N b F ν ∈ S ω₁) →
    ∀ (g : E) {U : Set ℂ} {γ : ℂ → V}, IsOpen U → DifferentiableOn ℂ γ U →
      MapsTo γ U (commonStrip n l b) →
      DifferentiableOn ℂ (fun z => N a (N b (F (γ z))) g) U

set_option maxHeartbeats 1400000 in
include hN hμ hω hl hχ hχinv hΛ in
theorem IsKPNormalizedIntertwiningFamily.differentiableOn_flatComposition :
    KPNormalizedFlatCompositionHolomorphyStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ω₀ := ω₀) (ω₁ := ω₁) (N := N) (l := l) := by
  intro a b hω₁ f hf F hF hsec g U γ hU hγ hγstrip
  obtain rfl := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ b ω₀ ω₁).mp hω₁
  rw [hF.eq_flatBorelFamily] at hsec ⊢
  let ωb := kpEisensteinWeylCharacter D c σ hσ b ω₀
  let χb (i j : Fin r) := χ (b⁻¹ i) (b⁻¹ j)
  let Λb (i j : Fin r) := Λ (b⁻¹ i) (b⁻¹ j)
  have hωb := IsKPEisensteinCharacter.weyl D c σ hσ hOpen hω b
  have hlb := IsKPEisensteinExponent.weyl D c σ hσ hl b
  have hχb : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ωb i j (χb i j) :=
    fun _ _ hij => isKPRootPowerHeckeCharacter_weyl_pullback hσ hχ b hij
  have hχbinv : ∀ i j, i ≠ j → χb j i = (χb i j)⁻¹ :=
    fun _ _ hij => hχinv _ _ ((b⁻¹).injective.ne hij)
  have hΛb : ∀ i j, i ≠ j → (χb i j).IsCompletedLFunction (Λb i j) :=
    fun _ _ hij => hΛ _ _ ((b⁻¹).injective.ne hij)
  let φ := kpNormalizedFlatSection D N b (flatBorelFamily P f)
  let L : Set E := {k | AdelicGL.infinite K r (P k) = 1 →
    ∀ η ∈ sourceStrip n l, ∀ e : E, φ η (e * k) = φ η e}
  have hL : L ∈ 𝓝 (1 : E) :=
    hN.eventually_right_invariant_kpNormalizedFlatSection hω hl hχ hχinv hΛ b hf
      (isFlatBorelFamily_flatBorelFamily P f)
  obtain ⟨ι, _, d, hOne, hspan⟩ := exists_kpSectionDerivativeSpanningFamily (K := K) (r := r)
  let C := kpSectionCompactExhaustion (D := D) (hOpen := hOpen) (hπ := hπ)
  let := derivativeTopology ωb L d C
  let J : (sectionLevel ωb L) →L[ℂ] ∀ i : ι × ℕ, C((⟨C i.2, C.isCompact i.2⟩ : Compacts E), ℂ) :=
    ⟨kpSectionDerivativeCoordinates L d C, continuous_induced_dom⟩
  have hJ : IsEmbedding J := isEmbedding_kpSectionDerivativeCoordinates L d C hOne
  intro t ht
  obtain ⟨Q, hQc, hQ, hQsub⟩ := exists_compact_subset (isOpen_strip n l) (hγstrip ht).1
  let Qc : Compacts V := ⟨Q, hQc⟩
  let B := U ∩ γ ⁻¹' interior Q
  have hB : IsOpen B := hγ.continuousOn.isOpen_inter_preimage hU isOpen_interior
  have htB : t ∈ B := ⟨ht, hQ⟩
  let q (z : ℂ) : Qc := if hz : z ∈ B then ⟨γ z, interior_subset hz.2⟩
    else ⟨γ t, interior_subset hQ⟩
  have hqval (z : ℂ) (hz : z ∈ B) : (q z : V) = γ z := by
    simp only [q, dite_eq_left hz]
  have hq : DifferentiableOn ℂ (fun z => (q z : V)) B :=
    (hγ.mono inter_subset_left).congr hqval
  let curve (z : ℂ) : sectionLevel ωb L :=
    ⟨⟨φ (q z : V), hsec _ (hQsub (q z).property)⟩,
      fun k hk hkinf => hk hkinf _ (hQsub (q z).property)⟩
  have hcoord (i : ι × ℕ) : DifferentiableOn ℂ (fun z => J (curve z) i) B :=
    hN.differentiableOn_kpNormalizedFlatDerivative hμ hω hl hχ hχinv hΛ b hf Qc hQsub
      (fun η => hsec _ (hQsub η.property)) (d i.1) ⟨C i.2, C.isCompact i.2⟩ q hB hq
  let G (x z : ℂ) :=
    N a (flatBorelFamily P (curve z).val.val (kpWeylParameter b (γ x))) g
  have h₁ (z : ℂ) (_hz : z ∈ B) : DifferentiableOn ℂ (fun x => G x z) B :=
    (hN.differentiableOn_flatValue hωb hlb hχb hχbinv hΛb a (curve z).val.property
      (isFlatBorelFamily_flatBorelFamily P (curve z).val.val) g).comp
      ((differentiable_weylParameter b).comp_differentiableOn (hγ.mono inter_subset_left))
      (fun _ hx => (hγstrip hx.1).2)
  have h₂ (x : ℂ) (hx : x ∈ B) : DifferentiableOn ℂ (G x) B := by
    let η := kpWeylParameter b (γ x)
    let R : Compacts V := ⟨{η}, isCompact_singleton⟩
    have hR : (R : Set V) ⊆ sourceStrip n (fun i => l (b⁻¹ i)) :=
      singleton_subset_iff.mpr (hγstrip hx.1).2
    let y : R := ⟨η, mem_singleton _⟩
    let eval : (sectionLevel ωb L) →L[ℂ] C(R, ℂ) :=
      ⟨hN.flatEvaluationOnCompact hμ hωb hlb hχb hχbinv hΛb L R hR a g,
        hN.continuous_flatEvaluationOnCompact hμ hωb hlb hχb hχbinv hΛb L d C hspan hL R hR a g⟩
    let value : (sectionLevel ωb L) →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ y).comp eval
    refine (differentiableOn_scalar_of_product_embedding (ι := ι × ℕ)
      (B := fun i => C((⟨C i.2, C.isCompact i.2⟩ : Compacts E), ℂ))
      («V» := sectionLevel ωb L) J hJ value (f := curve) hcoord).congr fun z _ => ?_
    exact (hN.flatEvaluationOnCompact_apply hμ hωb hlb hχb hχbinv hΛb L R hR a g (curve z) y).symm
  have hdiag := Langlands.Analysis.SeveralComplex.differentiableOn_diag_of_separately hB h₁ h₂
  have hval : DifferentiableOn ℂ (fun z => N a (N b (flatBorelFamily P f (γ z))) g) B := by
    refine hdiag.congr fun z hz => ?_
    change N a (N b (flatBorelFamily P f (γ z))) g =
      N a (flatBorelFamily P (φ (q z : V)) (kpWeylParameter b (γ z))) g
    rw [hqval z hz, flatBorelFamily_kpNormalizedFlatSection]
  exact (hval.differentiableAt (hB.mem_nhds htB)).differentiableWithinAt

end Langlands.KazhdanPatterson
