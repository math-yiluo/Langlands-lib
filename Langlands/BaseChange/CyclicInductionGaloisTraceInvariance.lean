import Langlands.BaseChange.CyclicInductionGaloisTraceInvarianceStatement
import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.BaseChange.CyclicInductionGaloisCompatibility
import Langlands.Representation.Character.TransportProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.BaseChange.GeneralLinearFiniteAlgebra

/-!
# Traces of Galois conjugates agree on matching tests

This module proves `CyclicInductionGaloisTraceInvarianceStatement` (Henniart–Herb, *Automorphic
induction for `GL(n)` (over local non-archimedean fields)*, 1995, §4.4, Remark 2, printed p. 149,
read as an identity of traces). Let `E/F` be cyclic of degree `d` with generator `σ₀`, and let a
Schwartz–Bruhat function `f` on `GL_m(E)`, supported in the elements regular semisimple in
`GL_{md}(F)`, have `κ`-matching orbital integrals with a function `φ` on `GL_{md}(F)`.

* `distribution_eq_of_regularOrbitalIntegral_eq`: over a nonarchimedean local field of
  characteristic zero, two Schwartz–Bruhat functions on `GL_n` with the same regular semisimple
  orbital integrals have the same trace in every irreducible admissible representation.
* `kappaOrbitalIntegral_conj_of_compatible`: `κ`-orbital integrals at conjugate elements.
* `exists_restrictionCentralizer_measures`: measures on the centralizer in `GL_{md}(F)` of the
  image of an element of `GL_m(E)` that agree with given ones on `GL_m(E)`.
* `orbitalIntegral_entrywiseAut_eq_of_areKappaMatching`: the orbital integrals of `f` are
  invariant under the entrywise action of `Gal(E/F)` (Henniart–Herb, §4.4, Remark 2).
* `cyclicInductionGaloisTraceInvariance`: the proof of the statement.

See the paired Markdown for the route.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped BigOperators

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w uV uW

section RegularDetermination

/-- **Traces are determined by regular semisimple orbital integrals.** For a nonarchimedean local
field `K` of characteristic zero, a Haar measure `μ` on `GL_n(K)` and an irreducible admissible
representation `ρ` of `GL_n(K)`: two Schwartz–Bruhat functions whose orbital integrals agree at
every regular semisimple element, for all centralizer and quotient measures compatible with `μ`,
have the same trace under `ρ`. -/
theorem distribution_eq_of_regularOrbitalIntegral_eq (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ) :
    haveI := LocalFieldTopology.generalLinear_t2Space K n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace K n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace K n
    letI : MeasurableSpace (GeneralLinear n K) := borel _
    haveI : BorelSpace (GeneralLinear n K) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure] {V : Type uV} [AddCommGroup V]
      [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n K) V) (hρ : IsAdmissible ρ),
      ρ.IsIrreducible → ∀ f₁ f₂ : SchwartzBruhat (GeneralLinear n K),
      (∀ γ : GeneralLinear n K, IsRegularSemisimple γ →
        ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
          (νγ : Measure (LeftQuotient (glCentralizer γ))),
          IsCompatible (glCentralizer γ) μ μγ νγ →
          orbitalIntegral γ νγ (f₁ : GeneralLinear n K → ℂ) = orbitalIntegral γ νγ f₂) →
      Character.distribution μ ρ hρ f₁ = Character.distribution μ ρ hρ f₂ := by
  classical
  let _ := LocalFieldTopology.generalLinear_t2Space K n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace K n
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace K n
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology K n
  let _ : MeasurableSpace (GeneralLinear n K) := borel _
  have _ : BorelSpace (GeneralLinear n K) := ⟨rfl⟩
  intro μ _ V _ _ ρ hρ hirr f₁ f₂ hf
  obtain ⟨Θ, hΘ, hΘloc⟩ := characterLocalIntegrability K n ρ hρ hirr
  have hΘconj (t : GeneralLinear n K) (ht : IsRegularSemisimple t) (x : GeneralLinear n K)
      (hxt : IsRegularSemisimple (x⁻¹ * t * x)) : Θ (x⁻¹ * t * x) = Θ t :=
    (hΘ.hasCharacterValue (hΘloc _ hxt)).unique
      ((hΘ.hasCharacterValue (hΘloc t ht)).conjugate x)
  obtain ⟨S, hS⟩ := WeylTorus.exists_isRepresentativeSet K n
  choose μT hμTH hμTR νT hνT using fun T : WeylTorus K n => T.exists_ordinaryMeasures μ
  have hregOpen : IsOpen {g : GeneralLinear n K | IsRegularSemisimple g} :=
    (regularSemisimpleOpenConull K n).1
  have hregT (T : WeylTorus K n) : MeasurableSet T.regularPoints :=
    (hregOpen.preimage continuous_subtype_val).measurableSet
  have hordT (T : WeylTorus K n) : T.HasOrdinaryLocalPushforwards μ
      (T.weightedOrdinaryOrbitMeasure (νT T) ((μT T).comap Subtype.val)
        T.discriminantWeight) := by
    have := hμTH T
    have := hμTR T
    exact ordinaryWeylHaarLocalPushforwards K n μ T (μT T) (νT T) (hνT T)
  have hμTσ (T : WeylTorus K n) : SigmaFinite (μT T) := by
    have := hμTH T
    let _ : LocallyCompactSpace T.val := T.isClosed_val.locallyCompactSpace
    let _ : SecondCountableTopology T.val :=
      inferInstanceAs (SecondCountableTopology ↥(T.val : Set (GeneralLinear n K)))
    infer_instance
  have hνTSF (T : WeylTorus K n) : SFinite (νT T) := by
    let _ := leftQuotient_locallyCompactSpace T.val
    let _ : SecondCountableTopology (LeftQuotient T.val) :=
      _root_.Topology.IsOpenQuotientMap.secondCountableTopology
        (leftQuotient_isOpenQuotientMap T.val)
    have := (hνT T).regular
    infer_instance
  have hτSF (T : WeylTorus K n) :
      SFinite ((μT T).comap (Subtype.val : T.regularPoints → _)) := by
    have := hμTσ T
    have : SigmaFinite ((μT T).comap (Subtype.val : T.regularPoints → _)) :=
      SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
        (by rw [map_comap_subtype_coe (hregT T)]; infer_instance)
    infer_instance
  have hne (T : WeylTorus K n) (t : T.regularPoints) : weylDiscriminant t.val.val ≠ 0 := by
    obtain ⟨hunit, hdet⟩ := det_ordinaryWeylDifferential t.val.val t.property
    exact hdet ▸ hunit.ne_zero
  have hwm (T : WeylTorus K n) : Measurable T.discriminantWeight :=
    (T.isLocallyConstant_discriminantWeight (hne T)).continuous.measurable
  -- the Weyl decomposition of a trace
  have hdecomp (f : SchwartzBruhat (GeneralLinear n K)) :
      Character.distribution μ ρ hρ f =
        ∑' T : S, ∫ t, T.val.ordinaryOrbitIntegrand (νT T.val) T.val.discriminantWeight
          (fun x => f x * Θ x) t ∂((μT T.val).comap Subtype.val) := by
    rw [(hΘ μ).2 f]
    have hg : Integrable (fun x => f x * Θ x) μ :=
      (hΘ μ).1.integrable_smul_left_of_hasCompactSupport f.locallyConstant.continuous
        f.hasCompactSupport
    obtain ⟨-, -, -, hEq⟩ := ordinaryWeylIntegralDecomposition K n μ S hS
      (fun T => νT T.val) (fun T => (μT T.val).comap Subtype.val)
      (fun T => T.val.discriminantWeight) (fun T => hνTSF T.val) (fun T => hτSF T.val)
      (fun T => hwm T.val)
      (fun T => Filter.Eventually.of_forall fun t => T.val.discriminantWeight_pos t (hne T.val t))
      (fun T => hordT T.val) _ hg.integrableOn
    have hFull : ∫ x, f x * Θ x ∂μ = ∫ x in {g | IsRegularSemisimple g}, f x * Θ x ∂μ := by
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
      have hnull := (regularSemisimpleOpenConull K n).2 μ
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx'
      exact absurd (not_not.1 hx) hx'
    rw [hFull, hEq]
  rw [hdecomp f₁, hdecomp f₂]
  refine tsum_congr fun T => integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have := hμTH T.val
  have := hμTR T.val
  obtain ⟨μγ, h1, h2, νγ, hc, -, hγ⟩ :=
    T.val.exists_orbitalIntegral_eq μ (μT T.val) (νT T.val) (hνT T.val) t
  have hinner (f : SchwartzBruhat (GeneralLinear n K)) :
      ∫ q, f (T.val.ordinaryOrbitMap (q, t)) * Θ (T.val.ordinaryOrbitMap (q, t)) ∂νT T.val =
        Θ t.val.val * orbitalIntegral t.val.val νγ (f : GeneralLinear n K → ℂ) := by
    have hpt (q : LeftQuotient T.val.val) :
        f (T.val.ordinaryOrbitMap (q, t)) * Θ (T.val.ordinaryOrbitMap (q, t)) =
          Θ t.val.val * f (T.val.ordinaryOrbitMap (q, t)) := by
      induction q using Quotient.inductionOn with
      | h x =>
        have hreg := T.val.isRegularSemisimple_ordinaryOrbitMap (Quotient.mk _ x, t)
        change f (x⁻¹ * t.val.val * x) * Θ (x⁻¹ * t.val.val * x) =
          Θ t.val.val * f (x⁻¹ * t.val.val * x)
        rw [hΘconj t.val.val t.property x hreg, mul_comm]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, hγ]
  rw [WeylTorus.ordinaryOrbitIntegrand, WeylTorus.ordinaryOrbitIntegrand, hinner f₁, hinner f₂,
    hf t.val.val t.property μγ νγ hc]

end RegularDetermination

section KappaConjugation

variable {K : Type w} [Field K] [TopologicalSpace K] [IsTopologicalRing K] {n : ℕ}
  [T2Space (GeneralLinear n K)] [LocallyCompactSpace (GeneralLinear n K)]
  [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]

/-- **`κ`-orbital integrals at conjugate elements.** Let `K` be a topological field with
`GL_n(K)` Hausdorff and locally compact, with its Borel σ-algebra, and let `μ` be a left
invariant measure on `GL_n(K)`. Let `g' = y⁻¹ g y` in `GL_n(K)`, let `κ ∘ det` be trivial on the
centralizer of `g`, and let `μT` and `μT'` be right invariant measures on the centralizers of `g`
and `g'`, with `μT'` finite on compact sets and positive on nonempty open sets, such that `μT'`
is the image of `μT` under `t ↦ y⁻¹ t y` (both read in `GL_n(K)`). For quotient measures `ν`
and `ν'` compatible with `μ / μT` and `μ / μT'`, `Λ_κ(φ, g') = κ(det y)⁻¹ Λ_κ(φ, g)`. -/
theorem kappaOrbitalIntegral_conj_of_compatible (κ : Kˣ →* Circle)
    (μ : Measure (GeneralLinear n K)) [μ.IsMulLeftInvariant]
    {g g' : GeneralLinear n K} (y : GeneralLinear n K)
    (hg' : g' = twistedConj (MonoidHom.id _) y g)
    (hω : ∀ t ∈ glCentralizer g, (κ.comp GeneralLinear.determinant) t = 1)
    (μT : Measure (glCentralizer g)) [μT.IsMulRightInvariant]
    (μT' : Measure (glCentralizer g')) [μT'.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μT'] [μT'.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient (glCentralizer g)))
    (ν' : Measure (LeftQuotient (glCentralizer g')))
    (hν : IsCompatible (glCentralizer g) μ μT ν)
    (hν' : IsCompatible (glCentralizer g') μ μT' ν')
    (hmap : Measure.map (fun t : glCentralizer g' => (t : GeneralLinear n K)) μT' =
      Measure.map (fun t : glCentralizer g => y⁻¹ * (t : GeneralLinear n K) * y) μT)
    (φ : GeneralLinear n K → ℂ) :
    kappaOrbitalIntegral κ g' ν' φ =
      ((κ (GeneralLinear.determinant y) : Circle) : ℂ)⁻¹ * kappaOrbitalIntegral κ g ν φ := by
  subst hg'
  have hclosed : ∀ δ : GeneralLinear n K, IsClosed (glCentralizer δ : Set (GeneralLinear n K)) :=
    fun δ => TraceFormula.isClosed_twistedCentralizer (MonoidHom.id _) continuous_id δ
  have hemb : MeasurableEmbedding
      (fun t : glCentralizer (twistedConj (MonoidHom.id _) y g) => (t : GeneralLinear n K)) :=
    (hclosed _).isClosedEmbedding_subtypeVal.measurableEmbedding
  let c := BaseChange.twistedCentralizerConj (MonoidHom.id (GeneralLinear n K)) g y
  have hc : Measurable c := c.continuous.measurable
  have hμT : μT' = μT.map c := by
    rw [← hemb.comap_map μT', ← hemb.comap_map (μT.map c), hmap,
      Measure.map_map hemb.measurable hc]
    congr 2
  subst hμT
  have hν₂ := isCompatible_map_twistedConj (MonoidHom.id _) g y μT (μT.map c) μ rfl ν hν
  have hν'eq : ν' = ν.map (twistedOrbitQuotientConj (MonoidHom.id _) g y) :=
    IsCompatible.unique (hclosed _) hν' hν₂
  subst hν'eq
  have hω' : ∀ t ∈ glCentralizer (twistedConj (MonoidHom.id _) y g),
      (κ.comp GeneralLinear.determinant) t = 1 := by
    intro t ht
    have hmem : y * t * y⁻¹ ∈ glCentralizer g := by
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at ht ⊢
      change t * (y⁻¹ * g * y) = (y⁻¹ * g * y) * t at ht
      calc y * t * y⁻¹ * g = y * (t * (y⁻¹ * g * y)) * y⁻¹ := by group
        _ = y * ((y⁻¹ * g * y) * t) * y⁻¹ := by rw [ht]
        _ = g * (y * t * y⁻¹) := by group
    have hdet : GeneralLinear.determinant (y * t * y⁻¹) = GeneralLinear.determinant t := by
      rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinear.determinant y),
        mul_inv_cancel_right]
    have h := hω _ hmem
    rwa [MonoidHom.comp_apply, hdet] at h
  unfold kappaOrbitalIntegral
  rw [dite_eq_left hω', dite_eq_left hω]
  let e := (twistedOrbitQuotientConj (MonoidHom.id (GeneralLinear n K)) g y).toMeasurableEquiv
  change (∫ q, weightedOrbitFunction (κ.comp GeneralLinear.determinant) _ hω' φ q
      ∂Measure.map e ν) =
    _ * ∫ q, weightedOrbitFunction (κ.comp GeneralLinear.determinant) g hω φ q ∂ν
  rw [integral_map_equiv e, ← integral_const_mul]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h t =>
    change ((κ.comp GeneralLinear.determinant) (y⁻¹ * t) : ℂ) *
        φ ((y⁻¹ * t)⁻¹ * (y⁻¹ * g * y) * (y⁻¹ * t)) =
      _ * (((κ.comp GeneralLinear.determinant) t : ℂ) * φ (t⁻¹ * g * t))
    rw [show (y⁻¹ * t)⁻¹ * (y⁻¹ * g * y) * (y⁻¹ * t) = t⁻¹ * g * t by group]
    simp only [MonoidHom.comp_apply, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv]
    ring

end KappaConjugation

section GaloisOrbital

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E] {d m : ℕ}

omit [FiniteDimensional F E] in
/-- Let `μG` be a Haar measure on `GL_{md}(F)`. For `δ ∈ GL_m(E)` whose image in `GL_{md}(F)` is
regular semisimple and a right invariant Haar measure `μT` on the centralizer of `δ`, there are a
right invariant Haar measure on the centralizer of the image of `δ` with the same image in
`GL_{md}(F)` and a quotient measure compatible with it and `μG`. -/
theorem exists_restrictionCentralizer_measures (b : Module.Basis (Fin d) F E)
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (δ : GeneralLinear m E) (hreg : IsRegularSemisimple (restrictionEmbedding b m δ))
    (μT : Measure (glCentralizer δ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant] :
    ∃ (μTG : Measure (glCentralizer (restrictionEmbedding b m δ))) (_ : μTG.IsHaarMeasure)
      (_ : μTG.IsMulRightInvariant)
      (νG : Measure (LeftQuotient (glCentralizer (restrictionEmbedding b m δ)))),
      IsCompatible (glCentralizer (restrictionEmbedding b m δ)) μG μTG νG ∧
      Measure.map (fun t : glCentralizer δ => restrictionEmbedding b m (t : GeneralLinear m E))
          μT =
        Measure.map
          (fun t : glCentralizer (restrictionEmbedding b m δ) => (t : GeneralLinear (m * d) F))
          μTG := by
  let _ := LocalFieldTopology.generalLinear_t2Space F (m * d)
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F (m * d)
  let _ : T2Space F := LocalFieldTopology.t2Space F
  let _ : T2Space E := LocalFieldTopology.t2Space E
  let e := restrictionCentralizerEquiv b δ hreg
  have hclosed := TraceFormula.isClosed_twistedCentralizer
    (MonoidHom.id (GeneralLinear (m * d) F)) continuous_id (restrictionEmbedding b m δ)
  let _ : LocallyCompactSpace (glCentralizer (restrictionEmbedding b m δ)) :=
    hclosed.locallyCompactSpace
  let _ : SecondCountableTopology (glCentralizer (restrictionEmbedding b m δ)) :=
    inferInstanceAs (SecondCountableTopology
      ↥((glCentralizer (restrictionEmbedding b m δ)) : Set (GeneralLinear (m * d) F)))
  have : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  have : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant F (m * d) μG
  have : (μT.map e).IsHaarMeasure := e.isHaarMeasure_map μT
  have : (μT.map e).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : (μT.map e).IsMulRightInvariant := isMulRightInvariant_map e μT
  obtain ⟨νG, hνG⟩ := compatibleMeasureExists _ hclosed μG (μT.map e)
  refine ⟨μT.map e, inferInstance, inferInstance, νG, hνG, ?_⟩
  have he : Measurable (e : glCentralizer δ → glCentralizer (restrictionEmbedding b m δ)) :=
    e.continuous.measurable
  rw [Measure.map_map measurable_subtype_coe he]
  rfl

/-- **Galois invariance of orbital integrals of matching functions** (Henniart–Herb, §4.4,
Remark 2). Let `f` on `GL_m(E)` be supported in the elements regular semisimple in `GL_{md}(F)`
and have `κ`-matching orbital integrals with `φ` on `GL_{md}(F)`. Then for every `γ ∈ GL_m(E)`,
every `e`, and `α` the entrywise action of `σ₀^e`, the orbital integrals of `f` at `α γ` and
at `γ`, for measures transported along `α`, agree. -/
theorem orbitalIntegral_entrywiseAut_eq_of_areKappaMatching [Infinite F] {σ₀ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ₀ d) (κ : Fˣ →* Circle)
    (hκ : κ.ker = LocalClassField.normSubgroup F E) (b : Module.Basis (Fin d) F E) (e₀ : E)
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (φ : GeneralLinear (m * d) F → ℂ) (f : GeneralLinear m E → ℂ)
    (hsupp : ∀ h, f h ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m h))
    (hmatch : AreKappaMatching b κ σ₀ e₀ μG μH φ f) (e : ℕ) (γ : GeneralLinear m E)
    (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μH μT ν) :
    orbitalIntegral (TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ e) m γ)
        (ν.map (glOrbitQuotientMap (TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ e) m) γ)) f =
      orbitalIntegral γ ν f := by
  let _ := LocalFieldTopology.generalLinear_t2Space F (m * d)
  let _ := LocalFieldTopology.generalLinear_t2Space E m
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  let _ : T2Space F := LocalFieldTopology.t2Space F
  let _ : T2Space E := LocalFieldTopology.t2Space E
  set α := TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ e) m with hα
  set S := restrictionGaloisUnit b (σ₀ ^ e) m with hS
  have hRα : ∀ h : GeneralLinear m E,
      restrictionEmbedding b m (α h) = S * restrictionEmbedding b m h * S⁻¹ :=
    fun h => restrictionEmbedding_entrywiseAut b (σ₀ ^ e) h
  have hconjS : ∀ h : GeneralLinear m E, restrictionEmbedding b m (α h) =
      twistedConj (MonoidHom.id _) S⁻¹ (restrictionEmbedding b m h) := by
    intro h
    rw [hRα]
    change _ = S⁻¹⁻¹ * _ * S⁻¹
    rw [inv_inv]
  by_cases hreg : IsRegularSemisimple (restrictionEmbedding b m γ)
  swap
  · have hzero : ∀ δ : GeneralLinear m E, ¬ IsRegularSemisimple (restrictionEmbedding b m δ) →
        ∀ ν' : Measure (LeftQuotient (glCentralizer δ)), orbitalIntegral δ ν' f = 0 := by
      intro δ hδ ν'
      have hz : twistedOrbitFunction (MonoidHom.id _) δ f = 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | h a =>
          change f (a⁻¹ * δ * a) = 0
          by_contra hne
          apply hδ
          have := hsupp _ hne
          rw [map_mul, map_mul, map_inv] at this
          exact (isRegularSemisimple_conj_iff _ _).1 this
      change (∫ q, twistedOrbitFunction (MonoidHom.id _) δ f q ∂ν') = 0
      rw [hz]
      exact integral_zero _ _
    have hreg' : ¬ IsRegularSemisimple (restrictionEmbedding b m (α γ)) := by
      rw [hconjS]
      exact fun h => hreg ((isRegularSemisimple_conj_iff _ _).1 h)
    rw [hzero _ hreg', hzero _ hreg]
  have hreg' : IsRegularSemisimple (restrictionEmbedding b m (α γ)) := by
    rw [hconjS]
    exact (isRegularSemisimple_conj_iff _ _).2 hreg
  -- matching at `γ`
  obtain ⟨μTG, _, _, νG, hνG, hmap⟩ := exists_restrictionCentralizer_measures b μG γ hreg μT
  have h1 := hmatch γ hreg μT μTG ν νG hν hνG hmap
  -- matching at `α γ`
  let μT' := μT.map (glCentralizerMap α γ)
  have : μT'.IsHaarMeasure := (glCentralizerMap α γ).isHaarMeasure_map μT
  have : μT'.IsMulRightInvariant := isMulRightInvariant_map _ μT
  have hμα : μH.map α = μH := TwistedVanDijk.map_entrywiseAut_eq (σ₀ ^ e) μH
  have hν' := isCompatible_glCentralizerMap α γ μH hμα μT ν hν
  obtain ⟨μTG', _, _, νG', hνG', hmap'⟩ :=
    exists_restrictionCentralizer_measures b μG (α γ) hreg' μT'
  have h2 := hmatch (α γ) hreg' μT' μTG' _ νG' hν' hνG' hmap'
  -- the two `κ`-orbital integrals
  have hRm : ∀ δ : GeneralLinear m E,
      Measurable (fun t : glCentralizer δ => restrictionEmbedding b m (t : GeneralLinear m E)) :=
    fun δ => ((isClosedEmbedding_restrictionEmbedding b).continuous.comp
      continuous_subtype_val).measurable
  let cS : GeneralLinear (m * d) F → GeneralLinear (m * d) F := fun u => S⁻¹⁻¹ * u * S⁻¹
  have hcS : Measurable cS :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hmapc : Measure.map
      (fun t : glCentralizer (restrictionEmbedding b m (α γ)) =>
        (t : GeneralLinear (m * d) F)) μTG' =
      Measure.map (fun t : glCentralizer (restrictionEmbedding b m γ) =>
        S⁻¹⁻¹ * (t : GeneralLinear (m * d) F) * S⁻¹) μTG := by
    calc Measure.map (fun t : glCentralizer (restrictionEmbedding b m (α γ)) =>
          (t : GeneralLinear (m * d) F)) μTG'
        = Measure.map (fun t : glCentralizer (α γ) =>
            restrictionEmbedding b m (t : GeneralLinear m E)) μT' := hmap'.symm
      _ = Measure.map ((fun t : glCentralizer (α γ) =>
            restrictionEmbedding b m (t : GeneralLinear m E)) ∘ glCentralizerMap α γ) μT :=
          Measure.map_map (hRm _) (glCentralizerMap α γ).continuous.measurable
      _ = Measure.map (cS ∘ fun t : glCentralizer γ =>
            restrictionEmbedding b m (t : GeneralLinear m E)) μT := by
          congr 1
          funext t
          change restrictionEmbedding b m (α t) = S⁻¹⁻¹ * restrictionEmbedding b m t * S⁻¹
          rw [hRα, inv_inv]
      _ = Measure.map cS (Measure.map (fun t : glCentralizer γ =>
            restrictionEmbedding b m (t : GeneralLinear m E)) μT) :=
          (Measure.map_map hcS (hRm _)).symm
      _ = Measure.map cS (Measure.map (fun t : glCentralizer (restrictionEmbedding b m γ) =>
            (t : GeneralLinear (m * d) F)) μTG) := by rw [hmap]
      _ = _ := Measure.map_map hcS measurable_subtype_coe
  have hω : ∀ t ∈ glCentralizer (restrictionEmbedding b m γ),
      (κ.comp GeneralLinear.determinant) t = 1 :=
    fun t ht => kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hκ γ hreg ht
  have hconj := kappaOrbitalIntegral_conj_of_compatible κ μG S⁻¹ (hconjS γ) hω μTG μTG' νG νG'
    hνG hνG' hmapc φ
  -- transfer factors and the sign
  have hΔ : inductionTransferFactor b κ σ₀ e₀ (α γ) =
      ((κ (inductionSign (F := F) m d) : Circle) : ℂ) ^ e *
        inductionTransferFactor b κ σ₀ e₀ γ :=
    inductionTransferFactor_entrywiseAut_pow hσ b κ e₀ γ e
  have hdetS : GeneralLinear.determinant S = inductionSign (F := F) m d ^ e := by
    rw [hS, restrictionGaloisUnit_pow, map_pow]
    congr 1
    apply Units.ext
    rw [determinant_restrictionGaloisUnit hσ b]
    simp [inductionSign]
  have hdet : ((κ (GeneralLinear.determinant S⁻¹) : Circle) : ℂ)⁻¹ =
      ((κ (inductionSign (F := F) m d) : Circle) : ℂ) ^ e := by
    rw [map_inv, map_inv, Circle.coe_inv, inv_inv, hdetS, map_pow, Circle.coe_pow]
  have hsq : ((κ (inductionSign (F := F) m d) : Circle) : ℂ) ^ 2 = 1 := by
    rw [← Circle.coe_pow, ← map_pow, inductionSign, ← pow_mul, mul_comm, pow_mul, neg_one_sq,
      one_pow, map_one, Circle.coe_one]
  rw [← h2, ← h1, hconj, hΔ, hdet]
  calc ((κ (inductionSign (F := F) m d) : Circle) : ℂ) ^ e *
        inductionTransferFactor b κ σ₀ e₀ γ *
        (((κ (inductionSign (F := F) m d) : Circle) : ℂ) ^ e *
          kappaOrbitalIntegral κ (restrictionEmbedding b m γ) νG φ)
      = (((κ (inductionSign (F := F) m d) : Circle) : ℂ) ^ 2) ^ e *
          (inductionTransferFactor b κ σ₀ e₀ γ *
            kappaOrbitalIntegral κ (restrictionEmbedding b m γ) νG φ) := by ring
    _ = _ := by rw [hsq, one_pow, one_mul]

/-- **Traces of Galois conjugates agree on matching tests** (Henniart–Herb, §4.4, Remark 2, read
as an identity of traces): the proof of `CyclicInductionGaloisTraceInvarianceStatement`. -/
theorem cyclicInductionGaloisTraceInvariance :
    CyclicInductionGaloisTraceInvarianceStatement.{u, v, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hσ _hm κ _hκc hκ b e₀ _he _hfix W _ _ τ hirr hτ
  classical
  let _ := LocalFieldTopology.generalLinear_t2Space F (m * d)
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  let _ := LocalFieldTopology.generalLinear_t2Space E m
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  let _ : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have _ : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear m E) := borel _
  have _ : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  intro μG _ μH _ φ f hsupp hmatch j hτj
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let α := TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ j) m
  have hα : MeasurePreserving α μH μH :=
    ⟨α.continuous.measurable, TwistedVanDijk.map_entrywiseAut_eq (σ₀ ^ j) μH⟩
  have hpull : IsAdmissible (τ.comp α.toMonoidHom) := hτj
  have h1 : Character.distribution μH
      (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ j : E ≃ₐ[F] E) : E →+* E))) hτj f =
      Character.distribution μH τ hτ (Hecke.TestFunction.pullback α.symm.toHomeomorph f) :=
    Character.distribution_comp_automorphism μH τ α hα hτ hpull f
  rw [h1]
  refine distribution_eq_of_regularOrbitalIntegral_eq E m μH τ hτ hirr _ _ ?_
  intro γ _ μγ _ _ νγ hνγ
  let α' := TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ (j * (d - 1))) m
  have hsymm (g : GeneralLinear m E) : α.symm g = α' g := by
    apply α.injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    change g = entrywiseAut (σ₀ ^ j) m (entrywiseAut (σ₀ ^ (j * (d - 1))) m g)
    have hd : j + j * (d - 1) = d * j := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hσ.pos.ne'
      rw [hk, Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    rw [← entrywiseAut_mul_apply, ← pow_add, hd, pow_mul, hσ.pow_eq_one, one_pow,
      entrywiseAut_one_apply]
  have hfun : ((Hecke.TestFunction.pullback α.symm.toHomeomorph f : SchwartzBruhat _) :
      GeneralLinear m E → ℂ) = (f : GeneralLinear m E → ℂ) ∘ α' := by
    funext g
    exact congrArg f (hsymm g)
  rw [hfun, ← orbitalIntegral_glOrbitQuotientMap α' γ νγ f]
  exact orbitalIntegral_entrywiseAut_eq_of_areKappaMatching hσ κ hκ b e₀ μG μH φ f hsupp hmatch
    (j * (d - 1)) γ μγ νγ hνγ

end GaloisOrbital

end Langlands.BaseChange
