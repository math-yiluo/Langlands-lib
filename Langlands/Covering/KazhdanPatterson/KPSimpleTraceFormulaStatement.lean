import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Analysis.OperatorIdeals
import Langlands.Analysis.OperatorTrace
import Langlands.Analysis.Local.QuotientMeasure
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Group.GL.Blocks

/-! # The simple trace formula for the number field Kazhdan–Patterson cover

The statement `KPSimpleTraceFormulaStatement` of the simple trace formula of Flicker and
Kazhdan, *Metaplectic correspondence*, Theorem of §18, for the number field cover `G̃(𝔸_K)` of
Kazhdan and Patterson, on the quotient `Ḡ = G̃(𝔸_K) / Ã` by the lift `Ã` of the positive real
scalars.

The module proves that `Ã` is a normal subgroup (`kpSplitCentreLift_normal`) acting trivially on
`L²(Ã σ(GL_r(K)) \ G̃(𝔸_K))` (`kpL2RightAction_eq_one_of_mem_splitCentreLift`), and defines the
right regular representation `kpSplitCentreQuotientAction` of `Ḡ` on this space.

The statement is not proved here. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open Langlands.TraceFormula (twistedCentralizer twistedOrbitFunction orbitalIntegral
  IsTwistedConjugate)
open Langlands.Induction (LeftQuotient)
open Langlands.Analysis.OperatorIdeals (IsHilbertSchmidt IsTraceClass operatorTrace)
open scoped Classical

attribute [local instance] trivialCoefficientAction

section SplitCentreQuotient

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The lift `Ã` of the positive real scalars is a normal subgroup of the adelic cover: its
generating set of `n`-th powers of elements over `A_G` is stable under conjugation, because
`A_G` consists of scalar matrices. -/
instance kpSplitCentreLift_normal : (kpSplitCentreLift D).Normal := by
  have hcentral : ∀ x : D.cocycle.Extension,
      kpNumberFieldAdelicProjection D x ∈ AdelicGL.splitCentre K r →
      ∀ h : AdelicGL K r, h * kpNumberFieldAdelicProjection D x * h⁻¹ =
        kpNumberFieldAdelicProjection D x := by
    rintro x ⟨z, -, hz⟩ h
    rw [← hz]
    change h * AdelicGL.scalar K r z * h⁻¹ = AdelicGL.scalar K r z
    rw [← (AdelicGL.scalar_commute K r z h).eq, mul_inv_cancel_right]
  refine ⟨fun y hy g => ?_⟩
  induction hy using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    refine Subgroup.subset_closure ⟨g * x * g⁻¹, ?_, conj_pow⟩
    rw [map_mul, map_mul, map_inv, hcentral x hx]
    exact hx
  | one => simp
  | mul a b _ _ ha hb =>
    have := Subgroup.mul_mem _ ha hb
    simpa [mul_assoc] using this
  | inv a _ ha =>
    have := Subgroup.inv_mem _ ha
    simpa [mul_assoc] using this

variable {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)

/-- Right translation by an element of `Ã` is the identity of `L²(Ã σ(GL_r(K)) \ G̃(𝔸_K))`. -/
theorem kpL2RightAction_eq_one_of_mem_splitCentreLift {a : D.cocycle.Extension}
    (ha : a ∈ kpSplitCentreLift D) : kpL2RightAction ν hν a = 1 := by
  have hid : LeftCosetSpace.rightTranslate (kpAutomorphicSubgroup D σ) a = id := by
    funext q
    induction q using Quotient.inductionOn with
    | _ x =>
      change LeftCosetSpace.rightTranslate _ a (LeftCosetSpace.mk _ x) = LeftCosetSpace.mk _ x
      rw [LeftCosetSpace.rightTranslate_mk, LeftCosetSpace.mk_eq_mk_iff]
      have hmem : x * a⁻¹ * x⁻¹ ∈ kpSplitCentreLift D :=
        (kpSplitCentreLift_normal D).conj_mem _ (Subgroup.inv_mem _ ha) x
      have : x * (x * a)⁻¹ = x * a⁻¹ * x⁻¹ := by group
      rw [this]
      exact Subgroup.mem_sup_left hmem
  apply LinearMap.ext
  intro f
  change Lp.compMeasurePreserving _ (hν a) f = f
  simp only [hid]
  exact Lp.compMeasurePreserving_id_apply f

/-- The right regular representation of `Ḡ = G̃(𝔸_K) / Ã` on
`L²(Ã σ(GL_r(K)) \ G̃(𝔸_K))`. -/
def kpSplitCentreQuotientAction :
    Representation ℂ (D.cocycle.Extension ⧸ kpSplitCentreLift D) (Lp ℂ 2 ν) :=
  QuotientGroup.lift (kpSplitCentreLift D) (kpL2RightAction ν hν)
    (fun _ ha => kpL2RightAction_eq_one_of_mem_splitCentreLift D ν hν ha)

end SplitCentreQuotient

/-- **Flicker–Kazhdan, Theorem of §18 (the simple trace formula for the cover).**

The setting is that of `KPGlobalLiftStatement`: the number field Kazhdan–Patterson cover
`G̃(𝔸_K)` of `GL_r(𝔸_K)`, `r = r' + 1 ≥ 2`, its rational lift `σ`, and a nonzero finite
right-invariant measure `ν` on `Ã σ(GL_r(K)) \ G̃(𝔸_K)`. Let `Ḡ = G̃(𝔸_K) / Ã`, with the quotient
topology of the adelic topology and its Borel σ-algebra, `Γ` the image of `σ(GL_r(K))` in `Ḡ`,
`R` the right regular representation of `Ḡ` on `L²(ν)` and `μ` a right-invariant Haar measure on
`Ḡ`. Let `u₀`, `u₁` be finite places and `f₁`, `f₂` continuous compactly supported functions on
`Ḡ` that are cuspidal at `u₀`: their integrals along every subgroup of the local cover at `u₀`
lifting the unipotent radical of a proper standard parabolic vanish. Assume that `R(f₁)` and
`R(f₂)` are Hilbert–Schmidt and that the convolution `f = f₁ * f₂` vanishes at every element
whose component at `u₁` is not regular elliptic. Then `R(f)` is trace class, and there are
finitely many rational elements `γ_j`, regular elliptic over `K` and at `u₁`, with pairwise
non-`Γ`-conjugate images `δ_j`, representing every rational class on whose `Ḡ`-class `f` is
nonzero, such that for all compatible measures on the centralizers `C_j` of `δ_j` in `Ḡ` and
on the quotients `C_j \ Ḡ` and `(Γ ∩ C_j) \ C_j`, the volumes of `(Γ ∩ C_j) \ C_j` are finite,
the orbit functions are integrable, and
`tr R(f) = ∑_j vol((Γ ∩ C_j) \ C_j) · ∫_{C_j \ Ḡ} f(x⁻¹ δ_j x) dx`. -/
def KPSimpleTraceFormulaStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection (r' + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r' + 1 + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection (r' + 1) K)),
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  ∀ [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)),
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
  ∀ (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν),
    ν ≠ 0 → IsFiniteMeasure ν →
  letI : ∀ v, MeasurableSpace (D.localCocycle v).Extension := fun _ => borel _
  haveI : ∀ v, BorelSpace (D.localCocycle v).Extension := fun _ => ⟨rfl⟩
  letI := D.adelicTopology
  haveI := D.adelic_isTopologicalGroup hOpen
  letI : MeasurableSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D) := borel _
  haveI : BorelSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D) := ⟨rfl⟩
  -- The image `Γ` of the rational points in `Ḡ = G̃(𝔸_K) / Ã`.
  let Γ : Subgroup (D.cocycle.Extension ⧸ kpSplitCentreLift D) :=
    σ.range.map (QuotientGroup.mk' (kpSplitCentreLift D))
  let R := kpSplitCentreQuotientAction D ν hν
  ∀ (μ : Measure (D.cocycle.Extension ⧸ kpSplitCentreLift D)) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (u₀ u₁ : HeightOneSpectrum (𝓞 K)),
  ∀ f₁ f₂ : D.cocycle.Extension ⧸ kpSplitCentreLift D → ℂ,
    Continuous f₁ → HasCompactSupport f₁ → Continuous f₂ → HasCompactSupport f₂ →
    -- `f₁` and `f₂` are cuspidal at `u₀`.
    (∀ B : GeneralLinear.BlockShape (r' + 1), 1 < B.length →
      ∀ N : Subgroup (D.localCocycle (.inl u₀)).Extension,
        N.map (projection (D.localCocycle (.inl u₀))) =
          B.unipotentSubgroup (placeCompletion K (.inl u₀)) →
        Set.InjOn (projection (D.localCocycle (.inl u₀))) N →
      ∀ μN : Measure N, μN.IsHaarMeasure →
      ∀ x y : D.cocycle.Extension ⧸ kpSplitCentreLift D,
        (∫ m, f₁ (x * QuotientGroup.mk (D.localEmbedding (.inl u₀) m.val) * y) ∂μN) = 0 ∧
        (∫ m, f₂ (x * QuotientGroup.mk (D.localEmbedding (.inl u₀) m.val) * y) ∂μN) = 0) →
    (∃ T₁ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, (∀ φ, T₁ φ = ∫ q, f₁ q • R q φ ∂μ) ∧ IsHilbertSchmidt T₁) →
    (∃ T₂ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, (∀ φ, T₂ φ = ∫ q, f₂ q • R q φ ∂μ) ∧ IsHilbertSchmidt T₂) →
  let f : D.cocycle.Extension ⧸ kpSplitCentreLift D → ℂ := fun g => ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂μ;
    -- `f` vanishes unless the component at `u₁` is regular elliptic.
    (∀ g : D.cocycle.Extension, ¬ IsRegularElliptic (g.right (.inl u₁)) →
      f (QuotientGroup.mk g) = 0) →
  ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν, (∀ φ, T φ = ∫ q, f q • R q φ ∂μ) ∧ IsTraceClass T ∧
    ∃ (m : ℕ) (γ : Fin m → GeneralLinear (r' + 1) K),
      let δ : Fin m → D.cocycle.Extension ⧸ kpSplitCentreLift D :=
        fun j => QuotientGroup.mk (σ (γ j))
      (∀ j k, IsTwistedConjugate Γ (MonoidHom.id _) (δ j) (δ k) → j = k) ∧
      (∀ j, IsRegularElliptic (γ j) ∧ IsRegularElliptic ((σ (γ j)).right (.inl u₁))) ∧
      (∀ γ' : GeneralLinear (r' + 1) K,
        (∃ x, f (x⁻¹ * QuotientGroup.mk (σ γ') * x) ≠ 0) →
        ∃ j, IsTwistedConjugate Γ (MonoidHom.id _) (δ j) (QuotientGroup.mk (σ γ'))) ∧
      ∀ [∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) (δ j)))]
        [∀ j, BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) (δ j)))]
        [∀ j, MeasurableSpace (LeftQuotient
          (Γ.subgroupOf (twistedCentralizer (MonoidHom.id _) (δ j))))]
        [∀ j, BorelSpace (LeftQuotient
          (Γ.subgroupOf (twistedCentralizer (MonoidHom.id _) (δ j))))]
        (μC : ∀ j, Measure (twistedCentralizer (MonoidHom.id _) (δ j)))
        [∀ j, (μC j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μC j)]
        [∀ j, (μC j).IsOpenPosMeasure]
        (νC : ∀ j, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) (δ j))))
        (νΓC : ∀ j, Measure (LeftQuotient
          (Γ.subgroupOf (twistedCentralizer (MonoidHom.id _) (δ j))))),
        (∀ j, Langlands.QuotientIntegration.IsCompatible
          (twistedCentralizer (MonoidHom.id _) (δ j)) μ (μC j) (νC j)) →
        (∀ j, Langlands.QuotientIntegration.IsCompatible
          (Γ.subgroupOf (twistedCentralizer (MonoidHom.id _) (δ j)))
          (μC j) Measure.count (νΓC j)) →
        (∀ j, νΓC j Set.univ ≠ ⊤) ∧
        (∀ j, Integrable (twistedOrbitFunction (MonoidHom.id _) (δ j) f) (νC j)) ∧
        operatorTrace T = ∑ j, ((νΓC j Set.univ).toReal : ℂ) * orbitalIntegral (δ j) (νC j) f

end Langlands.KazhdanPatterson
