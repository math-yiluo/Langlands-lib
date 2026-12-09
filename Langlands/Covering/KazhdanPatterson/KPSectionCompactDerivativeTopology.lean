import Langlands.Covering.KazhdanPatterson.KPSectionOrbitCoordinates
import Langlands.Covering.KazhdanPatterson.KPSectionSummation
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering
import Langlands.Covering.CentralCoverRationalQuotient
import Langlands.Global.AdelicGroupPolish
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded

/-! # The compact derivative topology on inducing sections of fixed level -/

noncomputable section
set_option autoImplicit false

open Bornology Filter MeasureTheory Set TopologicalSpace Topology
open scoped Classical Pointwise Topology

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global NumberField
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)

universe u v
attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω : kpPowerCenterPreimage D c →* ℂˣ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "T" => ArchimedeanGL.EnvelopingAlgebra K r

/-- Inducing sections invariant under the finite points in a prescribed
identity neighborhood. -/
def kpSectionsAtLevel (L : Set E) : Submodule ℂ (S ω) where
  carrier := {f | ∀ k ∈ L, AdelicGL.infinite K r (P k) = 1 → ∀ g, f.val (g * k) = f.val g}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun {x y} hx hy k hk hp g => by
    change x.val (g * k) + y.val (g * k) = x.val g + y.val g
    rw [hx k hk hp g, hy k hk hp g]
  smul_mem' a x hx := fun k hk hp g => by
    change a * x.val (g * k) = a * x.val g
    rw [hx k hk hp g]

local notation "sectionLevel" level => kpSectionsAtLevel (D := D) (c := c) (hOpen := hOpen)
  (hπ := hπ) (hA := hA) (hσ := hσ) (ω := ω) level

/-- The product of supremum-norm coordinates for a given family of compact
sets and enveloping operators. -/
def kpSectionDerivativeCoordinates {ι : Type*} (L : Set E) (b : ι → T) (C : CompactExhaustion E) :
    (sectionLevel L) →ₗ[ℂ] ∀ i : ι × ℕ, C((⟨C i.2, C.isCompact i.2⟩ : Compacts E), ℂ) := by
  let := D.adelic_isTopologicalGroup hOpen
  let hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  exact {
    toFun := fun f i => compactEnvelopingCoordinate hp f.val.2.1.2.1 f.val.2.1.2.2.1 (b i.1)
      ⟨C i.2, C.isCompact i.2⟩
    map_add' := fun f g => by
      funext i
      ext x
      exact congrFun (envelopingDerivative_add hp.isOpenMap (b i.1) f.val.2.1.2.1 g.val.2.1.2.1) x.val
    map_smul' := fun a f => by
      funext i
      ext x
      exact congrFun (envelopingDerivative_smul hp.isOpenMap (b i.1) a f.val.2.1.2.1) x.val }

local notation "derivativeCoordinates" L:arg b:arg C:arg => kpSectionDerivativeCoordinates (D := D)
  (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ) (ω := ω) L b C

/-- The topology of uniform convergence on each compact derivative coordinate. -/
abbrev kpSectionDerivativeTopology {ι : Type*} (L : Set E) (b : ι → T) (C : CompactExhaustion E) :
    TopologicalSpace (sectionLevel L) :=
  TopologicalSpace.induced (derivativeCoordinates L b C) inferInstance

local notation "derivativeTopology" L:arg b:arg C:arg => kpSectionDerivativeTopology (D := D)
  (c := c) (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ) (ω := ω) L b C

theorem isEmbedding_kpSectionDerivativeCoordinates {ι : Type*} (L : Set E) (b : ι → T)
    (C : CompactExhaustion E) (hOne : (1 : T) ∈ range b) :
    letI := derivativeTopology L b C
    IsEmbedding (derivativeCoordinates L b C) := by
  let := derivativeTopology L b C
  refine Function.Injective.isEmbedding_induced fun f g hfg => ?_
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨i, hi⟩ := hOne
  obtain ⟨m, hm⟩ := C.exists_mem x
  have heq := congrArg (fun y => y (i, m) ⟨x, hm⟩) hfg
  change envelopingDerivative P (b i) f.val.val x = envelopingDerivative P (b i) g.val.val x at heq
  rw [hi] at heq
  have hp := (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).isOpenMap
  have hOneApply (s : S ω) : envelopingDerivative P 1 s.val x = s.val x := by
    obtain ⟨φ, hφ⟩ := s.property.1.2.1 x
    rw [envelopingDerivative_eq_of_slice hp 1 hφ, ArchimedeanGL.envelopingAction_one]
    have h := (mem_of_mem_nhds hφ) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
    simpa only [mul_one] using h.symm
  rw [hOneApply, hOneApply] at heq
  exact heq

/-- A countable spanning family of enveloping operators, with an explicit identity coordinate. -/
theorem exists_kpSectionDerivativeSpanningFamily :
    ∃ (ι : Type) (_ : Countable ι) (b : ι → T), (1 : T) ∈ range b ∧
      Submodule.span ℂ (range b) = ⊤ := by
  let filtration := ArchimedeanGL.envelopingDegreeFiltration K r
  let basis (m : ℕ) := Module.finBasis ℂ (filtration m)
  let ι := Option (Σ m : ℕ, Fin (Module.finrank ℂ (filtration m)))
  let b : ι → T := fun i => i.elim 1 (fun j => (basis j.1 j.2).val)
  refine ⟨ι, inferInstance, b, ⟨none, rfl⟩, top_unique ?_⟩
  intro x _
  obtain ⟨m, hm⟩ := ArchimedeanGL.exists_mem_envelopingDegreeFiltration K r x
  have hb : Submodule.span ℂ (range (basis m)) ≤
      (Submodule.span ℂ (range b)).comap (filtration m).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨some ⟨m, i⟩, rfl⟩
  exact hb ((basis m).mem_span ⟨x, hm⟩)

section CompactExhaustion

open scoped CategoryTheory.MonObj

/-- A compact exhaustion of the covering group, obtained using properness of the
finite central covering. -/
def kpSectionCompactExhaustion [Finite A] : CompactExhaustion E := by
  letI : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  letI : WeaklyLocallyCompactSpace E := weaklyLocallyCompactSpace_of_isLocalHomeomorph
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  letI : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    Langlands.GroupScheme.GeneralLinear.smoothStatement (Fin r) (CommRingCat.of K)
  let G := AdelicGroupPoints K (kpLinearScheme K r)
  letI : SigmaCompactSpace G := inferInstanceAs (SigmaCompactSpace (AdelicGroupPoints K _))
  have hproper := (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).isProperMap
  letI : SigmaCompactSpace E := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨fun m => kpCoverProjection D ⁻¹' compactCovering G m,
      fun m => hproper.isCompact_preimage (isCompact_compactCovering G m), by
      apply eq_univ_of_forall
      intro x
      obtain ⟨m, hm⟩ := exists_mem_compactCovering (kpCoverProjection D x)
      exact mem_iUnion.mpr ⟨m, hm⟩⟩
  exact CompactExhaustion.choice E

end CompactExhaustion

theorem isKPBoundedSectionFamily_of_isVonNBounded {ι : Type*} (L : Set E) (b : ι → T)
    (C : CompactExhaustion E) (hspan : Submodule.span ℂ (range b) = ⊤)
    (hL : L ∈ 𝓝 (1 : E)) (s : Set (sectionLevel L)) :
    letI := derivativeTopology L b C
    IsVonNBounded ℂ s → IsKPBoundedSectionFamily (fun f : s => f.val.val) := by
  let := derivativeTopology L b C
  intro hs
  refine ⟨?_, fun d Q hQ => ?_⟩
  · filter_upwards [hL] with k hk hfin f g
    exact f.val.property k hk hfin g
  obtain ⟨m, hm⟩ := C.exists_superset_of_isCompact hQ
  let coordinates := derivativeCoordinates L b C
  have hcoords : Continuous coordinates := continuous_induced_dom
  have hp := (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ).isOpenMap
  let deriv (f : s) := envelopingDerivativeLinear hp f.val.val.property.1.2.1
  let bounded : Submodule ℂ T := {
    carrier := {a | ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : s) g, g ∈ Q → ‖deriv f a g‖ ≤ B}
    zero_mem' := ⟨0, le_rfl, by simp⟩
    add_mem' := by
      rintro a a' ⟨B, hB, h⟩ ⟨B', hB', h'⟩
      refine ⟨B + B', add_nonneg hB hB', fun f g hg => ?_⟩
      rw [map_add, Pi.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (h f g hg) (h' f g hg))
    smul_mem' := by
      rintro t a ⟨B, hB, h⟩
      refine ⟨‖t‖ * B, mul_nonneg (norm_nonneg _) hB, fun f g hg => ?_⟩
      rw [map_smul, Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (h f g hg) (norm_nonneg _) }
  have hgen : range b ⊆ bounded := by
    rintro _ ⟨i, rfl⟩
    let eval : (sectionLevel L) →ₗ[ℂ] C((⟨C m, C.isCompact m⟩ : Compacts E), ℂ) :=
      (LinearMap.proj (i, m)).comp coordinates
    have hcont : Continuous eval := (continuous_apply (i, m)).comp hcoords
    let U : Set (sectionLevel L) := {f | ‖eval f‖ < 1}
    have hU : U ∈ 𝓝 (0 : sectionLevel L) :=
      hcont.norm.continuousAt (Iio_mem_nhds (by rw [map_zero, norm_zero]; exact zero_lt_one))
    obtain ⟨B, hB, hAbs⟩ := (hs hU).exists_pos
    have hsub := hAbs (B : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hB.le])
    refine ⟨B, hB.le, fun f g hg => ?_⟩
    have hle : ‖eval f.val‖ ≤ B := by
      obtain ⟨z, hz, heq⟩ := hsub f.property
      change ‖eval z‖ < 1 at hz
      rw [← heq, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
      exact mul_le_of_le_one_right hB.le hz.le
    exact (ContinuousMap.norm_coe_le_norm (eval f.val) ⟨g, hm hg⟩).trans hle
  have hd : d ∈ Submodule.span ℂ (range b) := hspan ▸ Submodule.mem_top
  exact (Submodule.span_le.mpr hgen) hd

/-- A linear map bounded on compact-derivative bounded families of fixed level
is continuous for the countable compact derivative topology. -/
theorem continuous_of_isKPBoundedSectionFamily {ι : Type*} [Countable ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : Set E) (b : ι → T) (C : CompactExhaustion E) (hspan : Submodule.span ℂ (range b) = ⊤)
    (hL : L ∈ 𝓝 (1 : E)) (F : (sectionLevel L) →ₗ[ℂ] X)
    (hF : ∀ s : Set (sectionLevel L), IsKPBoundedSectionFamily (fun f : s => f.val.val) →
      ∃ B : ℝ, ∀ f : s, ‖F f.val‖ ≤ B) :
    letI := derivativeTopology L b C
    Continuous F := by
  let := derivativeTopology L b C
  have hInd : IsInducing (derivativeCoordinates L b C) := ⟨rfl⟩
  let : FirstCountableTopology (sectionLevel L) := hInd.firstCountableTopology
  let : IsTopologicalAddGroup (sectionLevel L) :=
    hInd.isTopologicalAddGroup (derivativeCoordinates L b C)
  let : ContinuousSMul ℂ (sectionLevel L) := continuousSMul_induced (derivativeCoordinates L b C)
  refine LinearMap.continuous_of_locally_bounded (σ := RingHom.id ℂ) («E» := (sectionLevel L))
    (F := X) F fun s hs =>
    (NormedSpace.isVonNBounded_iff' (𝕜 := ℂ)).mpr ?_
  obtain ⟨B, hB⟩ := hF s (isKPBoundedSectionFamily_of_isVonNBounded L b C hspan hL s hs)
  refine ⟨B, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hB ⟨f, hf⟩

section NormalizedEvaluation

variable [Finite A] {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

include hN hμ hω hl hχ hχinv hΛ in
/-- Point evaluation of the normalized flat value at a strip parameter is
continuous in a fixed-level section for the compact derivative topology. -/
theorem IsKPNormalizedIntertwiningFamily.continuous_kpSectionFlatValue
    {ι : Type*} [Countable ι] (L : Set E) (b : ι → T) (C : CompactExhaustion E)
    (hspan : Submodule.span ℂ (range b) = ⊤) (hL : L ∈ 𝓝 (1 : E))
    (w : Equiv.Perm (Fin r)) (g : E) {ν : Fin r → ℂ}
    (hν : ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1) :
    letI := derivativeTopology L b C
    Continuous (fun f : sectionLevel L => N w (flatBorelFamily P f.val.val ν) g) := by
  let := derivativeTopology L b C
  let F := (hN.flatValueEval hμ hω hl hχ hχinv hΛ w g ν).comp (sectionLevel L).subtype
  have hF : Continuous F := continuous_of_isKPBoundedSectionFamily L b C hspan hL F fun s hs => by
    obtain ⟨δ, hδ, B, _, hB⟩ :=
      norm_kpNormalizedFlatValue_le_of_boundedSectionFamily hN hμ hω hl hχ hχinv hΛ hs w g hν
    refine ⟨B, fun f => ?_⟩
    change ‖hN.flatValueEval hμ hω hl hχ hχinv hΛ w g ν f.val.val‖ ≤ B
    rw [hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g hν]
    exact hB ν (Metric.mem_ball_self hδ) hν f
  exact hF.congr fun f => hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g hν f.val

end NormalizedEvaluation

end Langlands.KazhdanPatterson
