import Langlands.TraceFormula.TwistedMatchingVia
import Langlands.BaseChange.ExactRegularNormCentralizer
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.BaseChange.CyclicProductQuotient
import Langlands.BaseChange.SplitMatchingConvolution

/-!
# Twisted matching at an exact regular norm from concordance

For a field `F`, a commutative `F`-algebra `S` with an automorphism `σ` of finite order whose
fixed points are the scalars, a regular semisimple `g ∈ GL_n(F)` and `δ ∈ GL_n(S)` whose ordered
`σ`-norm is exactly `g`, scalar extension identifies the centralizer of `g` with the
`σ`-centralizer of `δ` as topological groups. Concordance of test functions at `(δ, g)`
(Henniart–Lemaire, §I.2.5) then gives a twisted matching through this identification, once the
two orbit maps are closed embeddings. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure Topology

namespace Langlands.BaseChange

open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Integrable

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If the orbit map of `δ` is a closed embedding, the orbit function of a continuous compactly
supported function is integrable for every measure finite on compact sets. -/
theorem integrable_twistedOrbitFunction_of_isClosedEmbedding (θ : G →* G) (δ : G)
    (he : IsClosedEmbedding (twistedOrbitFunction θ δ id))
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) [IsFiniteMeasureOnCompacts ν]
    (f : G → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (twistedOrbitFunction θ δ f) ν := by
  have hEq : twistedOrbitFunction θ δ f = f ∘ twistedOrbitFunction θ δ id := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  rw [hEq]
  exact (hf.comp he.continuous).integrable_of_hasCompactSupport (hc.comp_isClosedEmbedding he)

end Integrable

section ExactNorm

variable {F : Type*} [Field F] {S : Type*} [CommRing S] [Algebra F S] {n l : ℕ}
  {σ : S ≃ₐ[F] S}

theorem baseChange_self (g : GeneralLinear n F) : baseChange F F n g = g := by
  ext i j
  rw [baseChange_apply_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- At an exact regular norm, scalar extension identifies the centralizer of `g` with the
`σ`-centralizer of `δ`, as groups. -/
def exactNormGLCentralizerMulEquiv (hinj : Function.Injective (algebraMap F S))
    (hfix : ∀ s : S, σ s = s ↔ s ∈ Set.range (algebraMap F S)) (hσ : σ ^ l = 1)
    {g : GeneralLinear n F} (hg : IsRegularSemisimple g) {δ : GeneralLinear n S}
    (hn : cyclicNorm σ l δ = baseChange F S n g) :
    glCentralizer g ≃* twistedCentralizer (entrywiseAut σ n).toMonoidHom δ :=
  (MulEquiv.subgroupCongr (by rw [glCentralizer_eq_centralizer, baseChange_self])).trans
    (exactRegularNormCentralizerEquiv (R := F) (Algebra.ofId F S) hinj hfix hσ hg hn)

theorem exactNormGLCentralizerMulEquiv_apply_val (hinj : Function.Injective (algebraMap F S))
    (hfix : ∀ s : S, σ s = s ↔ s ∈ Set.range (algebraMap F S)) (hσ : σ ^ l = 1)
    {g : GeneralLinear n F} (hg : IsRegularSemisimple g) {δ : GeneralLinear n S}
    (hn : cyclicNorm σ l δ = baseChange F S n g) (t : glCentralizer g) :
    (exactNormGLCentralizerMulEquiv hinj hfix hσ hg hn t : GeneralLinear n S) =
      baseChange F S n (t : GeneralLinear n F) :=
  rfl

variable [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace S] [IsTopologicalRing S]
  [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [SecondCountableTopology (GeneralLinear n F)]
  [T2Space (GeneralLinear n S)] [LocallyCompactSpace (GeneralLinear n S)]

/-- Scalar extension of invertible matrices is continuous when the structure map is. -/
theorem continuous_baseChange_of_continuous_algebraMap (hcont : Continuous (algebraMap F S)) :
    Continuous (baseChange F S n) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact (Continuous.matrix_map Units.continuous_val hcont)
  · refine (Continuous.matrix_map Units.continuous_coe_inv hcont).congr fun g => ?_
    change (g⁻¹ : GeneralLinear n F).val.map (algebraMap F S) = (baseChange F S n g)⁻¹.val
    rw [← map_inv]
    rfl

/-- At an exact regular norm, scalar extension identifies the centralizer of `g` with the
`σ`-centralizer of `δ`, as topological groups. The inverse is continuous by the open mapping
theorem. -/
def exactNormGLCentralizerEquiv (hcont : Continuous (algebraMap F S))
    (hθ : Continuous (entrywiseAut σ n))
    (hinj : Function.Injective (algebraMap F S))
    (hfix : ∀ s : S, σ s = s ↔ s ∈ Set.range (algebraMap F S)) (hσ : σ ^ l = 1)
    {g : GeneralLinear n F} (hg : IsRegularSemisimple g) {δ : GeneralLinear n S}
    (hn : cyclicNorm σ l δ = baseChange F S n g) :
    glCentralizer g ≃ₜ* twistedCentralizer (entrywiseAut σ n).toMonoidHom δ :=
  let e := exactNormGLCentralizerMulEquiv hinj hfix hσ hg hn
  have hC : IsClosed (glCentralizer g : Set (GeneralLinear n F)) :=
    isClosed_twistedCentralizer (MonoidHom.id _) continuous_id g
  have hC' : IsClosed (twistedCentralizer (entrywiseAut σ n).toMonoidHom δ :
      Set (GeneralLinear n S)) :=
    isClosed_twistedCentralizer (entrywiseAut σ n).toMonoidHom hθ δ
  have : LocallyCompactSpace (glCentralizer g) := hC.locallyCompactSpace
  have : SecondCountableTopology (glCentralizer g) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : LocallyCompactSpace (twistedCentralizer (entrywiseAut σ n).toMonoidHom δ) :=
    hC'.locallyCompactSpace
  have he : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_baseChange_of_continuous_algebraMap hcont).comp continuous_subtype_val
  have ho : IsOpenMap e := e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective he
  { e with
    continuous_toFun := he
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousOpen he ho).symm.continuous }

theorem exactNormGLCentralizerEquiv_apply_val (hcont : Continuous (algebraMap F S))
    (hθ : Continuous (entrywiseAut σ n))
    (hinj : Function.Injective (algebraMap F S))
    (hfix : ∀ s : S, σ s = s ↔ s ∈ Set.range (algebraMap F S)) (hσ : σ ^ l = 1)
    {g : GeneralLinear n F} (hg : IsRegularSemisimple g) {δ : GeneralLinear n S}
    (hn : cyclicNorm σ l δ = baseChange F S n g) (t : glCentralizer g) :
    (exactNormGLCentralizerEquiv hcont hθ hinj hfix hσ hg hn t : GeneralLinear n S) =
      baseChange F S n (t : GeneralLinear n F) :=
  rfl

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n S)] [BorelSpace (GeneralLinear n S)]

/-- Concordance at an exact regular norm, with closed orbit maps on both sides, is twisted
matching through scalar extension of the centralizer, for continuous compactly supported
test functions. -/
theorem twistedMatchingVia_of_concordAt (hcont : Continuous (algebraMap F S))
    (hθ : Continuous (entrywiseAut σ n))
    (hinj : Function.Injective (algebraMap F S))
    (hfix : ∀ s : S, σ s = s ↔ s ∈ Set.range (algebraMap F S)) (hσ : σ ^ l = 1)
    {g : GeneralLinear n F} (hg : IsRegularSemisimple g) {δ : GeneralLinear n S}
    (hn : cyclicNorm σ l δ = baseChange F S n g)
    {μF : Measure (GeneralLinear n F)} {μE : Measure (GeneralLinear n S)}
    {f : GeneralLinear n F → ℂ} {φ : GeneralLinear n S → ℂ}
    (hconc : ConcordAt σ l μF μE φ f δ g)
    (heF : IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) g id))
    (heE : IsClosedEmbedding
      (twistedOrbitFunction (entrywiseAut σ n).toMonoidHom δ id))
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    TwistedMatchingVia (MonoidHom.id (GeneralLinear n F)) (entrywiseAut σ n).toMonoidHom g δ
      (exactNormGLCentralizerEquiv hcont hθ hinj hfix hσ hg hn) μF μE f φ := by
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  let Ψ := exactNormGLCentralizerEquiv hcont hθ hinj hfix hσ hg hn
  have hHaar : μC'.IsHaarMeasure := by
    rw [← hmap]
    exact Ψ.isHaarMeasure_map μC
  have : IsFiniteMeasureOnCompacts ν := by
    have := hν.regular
    infer_instance
  have : IsFiniteMeasureOnCompacts ν' := by
    have := hν'.regular
    infer_instance
  have hassoc : IsAssociatedMeasure σ l δ g μC' μC := by
    refine ⟨1, by rw [inv_one, one_mul, mul_one, hn], ?_⟩
    have hΨ : Measurable (Ψ : glCentralizer g → _) := (map_continuous Ψ).measurable
    have hv : Measurable (fun c : twistedCentralizer (entrywiseAut σ n).toMonoidHom δ =>
        (1 : GeneralLinear n S)⁻¹ * (c : GeneralLinear n S) * 1) :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable
    change Measure.map (fun c : twistedCentralizer (entrywiseAut σ n).toMonoidHom δ =>
        (1 : GeneralLinear n S)⁻¹ * (c : GeneralLinear n S) * 1) μC' =
      Measure.map (fun t : glCentralizer g => baseChange F S n (t : GeneralLinear n F)) μC
    rw [← hmap, Measure.map_map hv hΨ]
    congr 1
    funext t
    simp only [Function.comp_apply, inv_one, one_mul, mul_one]
    rfl
  let μδ : Measure (sigmaCentralizer σ n δ) := μC'
  have : μδ.IsHaarMeasure := by exact hHaar
  have : μδ.IsMulRightInvariant := by exact ‹μC'.IsMulRightInvariant›
  have heq := hconc μδ μC ν' ν hν' hν hassoc
  exact ⟨integrable_twistedOrbitFunction_of_isClosedEmbedding _ g heF ν f hf hfc,
    integrable_twistedOrbitFunction_of_isClosedEmbedding _ δ heE ν' φ hφ hφc, heq.symm⟩

end ExactNorm

section ClosedOrbits

/-- The conjugacy orbit map of a regular semisimple element of `GL_n(K)` is a closed
embedding. -/
theorem isClosedEmbedding_glOrbit {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] {n : ℕ} [LocallyCompactSpace (GeneralLinear n K)]
    [SigmaCompactSpace (GeneralLinear n K)] {g : GeneralLinear n K}
    (hg : IsRegularSemisimple g) :
    IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id (GeneralLinear n K)) g id) := by
  refine isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id _) continuous_id g ?_
  have h := isClosed_regularSemisimpleOrbit g hg
  rw [Langlands.HarmonicAnalysis.Distribution.conjAct_orbit_eq] at h
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x⁻¹, by change x⁻¹ * g * x⁻¹⁻¹ = x⁻¹ * g * x; rw [inv_inv]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a⁻¹, by change a⁻¹⁻¹ * g * a⁻¹ = a * g * a⁻¹; rw [inv_inv]⟩

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {m : ℕ} (κ : H ≃ₜ* (Fin (m + 1) → G)) (σ : H →* H) (τ : G →* G)
  (hshift : ∀ (x : H) (i : Fin m), κ (σ x) i.castSucc = κ x i.succ)
  (hwrap : ∀ x : H, κ (σ x) (Fin.last m) = τ (κ x 0))

include hshift hwrap in
/-- For a cyclic product `κ : H ≃ (Fin (m + 1) → G)` with shift and wrap relations, the twisted
orbit map of `δ` is a closed embedding when that of the ordered product of the coordinates of
`δ` is. -/
theorem isClosedEmbedding_twistedOrbitFunction_cyclicProduct (δ : H)
    (hU : IsClosedEmbedding (twistedOrbitFunction τ (List.ofFn (κ δ)).prod id)) :
    IsClosedEmbedding (twistedOrbitFunction σ δ id) := by
  let Θ := cyclicProductQuotientChart κ σ τ hshift hwrap δ
  have hfun : twistedOrbitFunction σ δ id =
      (κ.symm ∘ splitProductFiberChart m ∘
        Prod.map (twistedOrbitFunction τ (List.ofFn (κ δ)).prod id) id) ∘ Θ := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change twistedConj σ x δ = κ.symm (splitProductFiberChart m
        (Prod.map (twistedOrbitFunction τ (List.ofFn (κ δ)).prod id) id
          (Θ (leftQuotientMap (twistedCentralizer σ δ) x))))
      rw [cyclicProductQuotientChart_mk]
      change twistedConj σ x δ = κ.symm (splitProductFiberChart m
        (twistedConj τ (cyclicProductAmbientChart κ δ x).1 (List.ofFn (κ δ)).prod,
          (cyclicProductAmbientChart κ δ x).2))
      rw [splitProductFiberChart_apply,
        ← cyclicProductAmbientChart_twistedConj κ σ τ hshift hwrap δ x,
        ContinuousMulEquiv.symm_apply_apply]
  rw [hfun]
  exact κ.symm.toHomeomorph.isClosedEmbedding.comp
    ((splitProductFiberChart m).isClosedEmbedding.comp
      (hU.prodMap IsClosedEmbedding.id)) |>.comp Θ.isClosedEmbedding

end ClosedOrbits

end Langlands.BaseChange
