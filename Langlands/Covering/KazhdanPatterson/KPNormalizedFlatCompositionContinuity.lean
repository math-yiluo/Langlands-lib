import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatDerivativeContinuity
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningRegularCocycle

/-! Continuity of successive normalized flat values on the common strip. -/

noncomputable section

open Filter MeasureTheory NumberField Set TopologicalSpace Topology
open scoped Classical Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.ArchimedeanGL (EnvelopingAlgebra)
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
local notation "V" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)
local notation "sectionLevel" character:arg L:arg =>
  kpSectionsAtLevel (D := D) (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
    (ω := character) L
local notation "derivativeTopology" character:arg L:arg d:arg C:arg => kpSectionDerivativeTopology
  (D := D) (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ) (ω := character) L d C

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

include hOpen hπ hA hσ

/-- The composite normalized evaluation is continuous wherever the source and
Weyl-conjugate parameters are both in their strips. -/
def KPNormalizedFlatCompositionContinuityStatement : Prop :=
  have := ‹Finite A›;
  ∀ (a b : W), IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K b)) ω₀ ω₁ →
    ∀ {f : E → ℂ}, f ∈ S ω₀ → ∀ {F : V → E → ℂ}, IsFlatBorelFamily P f F →
    (∀ ν ∈ sourceStrip n l, kpNormalizedFlatSection D N b F ν ∈ S ω₁) →
    ∀ g : E, ContinuousOn (fun ν => N a (N b (F ν)) g) (commonStrip n l b)

set_option maxHeartbeats 1400000 in
include hN hμ hω hl hχ hχinv hΛ in
theorem IsKPNormalizedIntertwiningFamily.continuousOn_flatComposition :
    KPNormalizedFlatCompositionContinuityStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ω₀ := ω₀) (ω₁ := ω₁) (N := N) (l := l) := by
  intro a b hω₁ f hf F hF hsec g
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
  let L : Set E := {k | AdelicGL.infinite K r (P k) = 1 →
    ∀ η ∈ sourceStrip n l, ∀ e : E, kpNormalizedFlatSection D N b (flatBorelFamily P f) η (e * k) =
      kpNormalizedFlatSection D N b (flatBorelFamily P f) η e}
  have hL : L ∈ 𝓝 (1 : E) :=
    hN.eventually_right_invariant_kpNormalizedFlatSection hω hl hχ hχinv hΛ b hf
      (isFlatBorelFamily_flatBorelFamily P f)
  obtain ⟨ι, _, d, _, hspan⟩ := exists_kpSectionDerivativeSpanningFamily (K := K) (r := r)
  let C := kpSectionCompactExhaustion (D := D) (hOpen := hOpen) (hπ := hπ)
  let := derivativeTopology ωb L d C
  intro ν hν
  obtain ⟨Q, hQc, hQ, hQsub⟩ := exists_compact_subset (isOpen_strip n l) hν.1
  let Qc : Compacts V := ⟨Q, hQc⟩
  have hQnhds : Q ∈ 𝓝 ν := mem_interior_iff_mem_nhds.mp hQ
  let q : Qc := ⟨ν, mem_of_mem_nhds hQnhds⟩
  let sectionAt (η : Qc) : sectionLevel ωb L :=
    ⟨⟨kpNormalizedFlatSection D N b (flatBorelFamily P f) (η : V), hsec η (hQsub η.property)⟩,
      fun k hk hkinf => hk hkinf η (hQsub η.property)⟩
  have hsectionAt : Continuous sectionAt := by
    refine continuous_induced_rng.mpr (continuous_pi fun i => ?_)
    exact hN.continuous_kpNormalizedFlatDerivative hμ hω hl hχ hχinv hΛ b hf Qc hQsub
      (fun η => hsec η (hQsub η.property)) (d i.1) ⟨C i.2, C.isCompact i.2⟩
  let pair (η : Qc) : V × sectionLevel ωb L := (kpWeylParameter b (η : V), sectionAt η)
  have hpair : Continuous pair :=
    ((kpWeylParameterHomeomorph b).continuous.comp continuous_subtype_val).prodMk hsectionAt
  have houter := hN.continuousAt_flatJointEvaluation hμ hωb hlb hχb hχbinv hΛb L d C hspan hL
    a g (pair q) hν.2
  have hcomp : ContinuousAt (fun η : Qc => N a (N b (flatBorelFamily P f η)) g) q := by
    refine (houter.comp (f := pair) hpair.continuousAt).congr (.of_forall fun η => ?_)
    exact congrArg (fun v : E → ℂ => N a v g) (flatBorelFamily_kpNormalizedFlatSection b
      (flatBorelFamily P f) (η : V))
  have hwithin := (continuousWithinAt_iff_continuousAt_domRestrict
    (fun η : V => N a (N b (flatBorelFamily P f η)) g) q.property).mpr hcomp
  exact (hwithin.continuousAt hQnhds).continuousWithinAt

set_option maxHeartbeats 800000 in
include hN hμ hω hl hχ hχinv hΛ in
/-- An identity on the common strip intersected with a dense set extends to the
entire common strip, using continuity of the composite normalized values. -/
theorem IsKPNormalizedIntertwiningFamily.flatValueCocycleAt_of_dense
    (a b : W) (hω₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K b)) ω₀ ω₁)
    {f : E → ℂ} (hf : f ∈ S ω₀) {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F)
    (hsec : ∀ ν ∈ sourceStrip n l, kpNormalizedFlatSection D N b F ν ∈ S ω₁)
    {R : Set V} (hR : Dense R)
    (hcomp : ∀ ν ∈ commonStrip n l b ∩ R, N (a * b) (F ν) = N a (N b (F ν)))
    {ν : V} (hν : ν ∈ commonStrip n l b) :
    KPNormalizedFlatValueCocycleAt (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
      N a b ω₁ (F ν) ν := by
  refine ⟨⟨kpNormalizedFlatSection D N b F ν, hsec ν hν.1,
    flatBorelFamily_kpNormalizedFlatSection b F ν⟩, ?_⟩
  have hCommon : IsOpen (commonStrip n l b) :=
    (isOpen_strip n l).inter ((isOpen_strip n _).preimage (kpWeylParameterHomeomorph b).continuous)
  funext g
  have hleft : ContinuousOn (fun η => N (a * b) (F η) g) (commonStrip n l b) :=
    (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ (a * b) hf hF g).continuousOn.mono
      inter_subset_left
  have hright := hN.continuousOn_flatComposition hμ hω hl hχ hχinv hΛ a b hω₁ hf hF hsec g
  exact Set.EqOn.of_subset_closure (fun η hη => congrFun (hcomp η hη) g) hleft hright
    inter_subset_left (hR.open_subset_closure_inter hCommon) hν

end Langlands.KazhdanPatterson
