import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbitComparison
import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryVanishing
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteComparison
import Langlands.Covering.KazhdanPatterson.KPTraceGoodCriterion

/-! # Finite trace expansions for matched factored tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global Filter KTheory
open NormalizedTwoCocycle.Extension (inl)
open GeneralLinear (scalar)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open private select_places from Langlands.Covering.KazhdanPatterson.KPTraceFactoredPair
open private normalize_conj from Langlands.Covering.KazhdanPatterson.KPTraceRestrictedOrbit

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "X" => RationalGL K r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "E" => kpAdelicGLEval r
local notation "Z" => twistedCentralizer (MonoidHom.id _)

section Exceptional
variable {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D

set_option maxHeartbeats 1000000 in
/-- One vanishing factor suffices for a linear orbit of the factored tests. -/
theorem kpTraceFactoredPair.vanish [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {hr : r ≠ 0} {ε : A →* ℂˣ} {x : X} (hx : IsRegularSemisimple x)
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, (D.localCocycle w).Extension → ℂ}
    {F : H → ℂ} {U : M → ℂ} (ht : kpTraceFactoredPair D hr ε f u F U)
    (v : FinitePlace K) (hz : ∀ ν : Measure (LeftQuotient (Z ((B) (.inl v) x))), ν.Regular →
      (∀ g, MeasurePreserving (rightTranslate _ g) ν ν) → orbitalIntegral ((B) (.inl v) x) ν (f (.inl v)) = 0)
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    orbitalIntegral (R x) b.orbital F = 0 := by
  obtain ⟨S₀,h₀⟩ := select_places ht.2.2
  obtain ⟨S₁,h₁⟩ := kpTraceUnitDet_exists (R x).val
  let S := (S₀ ∪ S₁) ∪ (kpTraceWeylSupport x hx ∪ {v})
  have hs := h₀ S (Finset.subset_union_left.trans Finset.subset_union_left)
  have hd := h₁ S (Finset.subset_union_right.trans Finset.subset_union_left)
  have hv : Sum.inl v ∈ kpSelectedCoverPlaces S := Finset.inl_mem_disjSum.mpr (by simp [S])
  let φ : ∀ w : V, LeftQuotient (Z ((B) w x)) → ℂ := fun w =>
    twistedOrbitFunction (MonoidHom.id _) ((B) w x) (f w)
  let ψ : ∀ w : V, LeftQuotient (Z ((B) w x)) → ℂ := fun w => if w = .inl v then 0 else φ w
  have h : kpTraceOrbitProducts (kpTracePlaces S) hr x (twistedOrbitFunction (MonoidHom.id _) (R x) F) 0 := by
    refine kpTraceOrbitProducts.of_weyl S hx hx (by
      simp [S, Finset.subset_iff]
      exact fun _ h => .inr (.inr (.inr h))) φ ψ
      (kpTraceTailIndicator S) (kpTraceTailIndicator_congr S) ?_ ?_ ?_
    · intro a
      rw [twistedOrbitFunction_mk, MonoidHom.id_apply, ← normalize_conj, ht.1]
      refine kpTraceTailProduct_eq S _ _ (fun w hw => (hs w hw).1 _ ((hd.conj a) w hw)) |>.trans ?_
      congr 1
      apply Finset.prod_congr rfl
      intro w _
      change f w (E w (a⁻¹ * AdelicGL.rational K r x * a)) = _
      rw [map_mul, map_mul, map_inv, kpAdelicGLEval_rational]
      rfl
    · intro a
      rw [Finset.prod_eq_zero hv (by simp [ψ]), zero_mul]
      rfl
    · intro w _ ν hν ht'
      by_cases hw : w = .inl v
      · subst w
        have he : (∫ t, φ (.inl v) t ∂ν) = 0 := hz ν hν ht'
        simp [ψ, he]
      · simp [ψ, hw]
  have he := kpTraceOrbitProducts.integral_eq (kpTracePlaces S) hx h b
  exact he.trans (integral_zero _ _)
end Exceptional

open GlobalClassFieldTheory.Reciprocity GroupScheme
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- Factorization, local matching and vanishing at an auxiliary finite place for a pair of full tests. -/
def kpTraceMatchedTests (hr : r ≠ 0) (F : H → ℂ) (U : M → ℂ) : Prop :=
  ∃ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, ((D).localCocycle w).Extension → ℂ),
    kpTraceFactoredPair D hr C.ε.val f u F U ∧
    (∀ v, kpTraceFiniteMatch C v (f (.inl v)) (u (.inl v))) ∧ kpTraceInfiniteMatch C f u ∧
    ∃ v : FinitePlace K, kpTraceExceptionalZero
      (F := (NumberField.HeightOneSpectrum.adicAbv K v).Completion) K n (f (.inl v))

set_option maxHeartbeats 1500000 in
/-- Matched full tests give equal finite regular elliptic expansions of the cut tests. -/
theorem kpTraceMatchedTests.compare (hgood : KPGoodRegularSupportStatement) (hr : 0 < r)
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure M} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure H}, μ.map (kpSplitCentreQuotientProjection D hr.ne') = ν →
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ) {l b : ℂ},
      kpTraceFiniteExpansion Δ R ν s.cut l → kpTraceFiniteExpansion Γ ((q).comp σ) μ t.cut b →
      kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε t.f →
      kpTraceMatchedTests C hr.ne' s.full t.full → b = l := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ μ _ _ ν hm s t l b hl hb ha ht
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hS := WeilHilbertSymbol.kpTraceRationalCentralScalars_eq hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff hr σ hσ
  refine kpTrace_finite_comparison D σ hσ hr C.levels C.proj hA hζ C.ε hS ?_ hm s t hl hb ha ?_ ?_
  · intro x hx
    have he := WeilHilbertSymbol.good_rational_iff_central_mul_pow hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff hgood hr σ hσ x hx
    rw [hS] at he
    exact he.mp
  all_goals
    obtain ⟨f,u,hf,hfin,hinf,v,hv⟩ := ht
    obtain ⟨hsc,hlc⟩ := kpSplitCentreQuotient_countable_lc D C.levels C.proj
    have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr.ne'
    let := hq.locallyCompactSpace
    let := _root_.Topology.IsOpenQuotientMap.secondCountableTopology hq
    let : T2Space H :=
      (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
    have hν : ν.IsHaarMeasure ∧ ν.IsMulRightInvariant := by
      rw [← hm]
      exact kpTraceProjection_haar D hr.ne' C.levels C.proj hA μ
    obtain ⟨_,_⟩ := hν
  · intro x hx hn
    exact kpTraceFactoredPair.vanish hx.1 hf v (hv x hx.1 hn)
  · exact kpTrace_star_orbit_comparison C f u hr.ne' hf hfin hinf

end Langlands.KazhdanPatterson
