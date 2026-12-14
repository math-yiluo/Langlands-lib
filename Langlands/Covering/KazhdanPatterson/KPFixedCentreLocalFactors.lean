import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularPair
import Langlands.Covering.KazhdanPatterson.KPFixedCentreGeometry

/-! # Local orbital functions in the fixed-centre comparison -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl)
open MeasureTheory JacquetLanglands GeneralLinear Global TraceFormula BaseChange QuotientIntegration
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity NumberField
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)

local notation "P" => HeightOneSpectrum (𝓞 K)
set_option hygiene false in
local notation "L" => fun v : P => GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "σ" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
set_option hygiene false in
local notation "κ" => fun v => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
set_option hygiene false in
local notation "H" => fun v => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
set_option hygiene false in
local notation "X" => fun v => kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) (κ v) (H v) c
set_option hygiene false in
local notation "loc" => fun (x : GeneralLinear r K) (v : P) =>
  baseChange K (HeightOneSpectrum.adicAbv K v).Completion r x
local notation "G" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
open Filter
open NormalizedTwoCocycle.Extension (sectionMap)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
local notation "I" => KTheory.NumberFieldPlace K
local notation "B" => fun (x : RationalGL K r) (v : I) => baseChange K (KTheory.placeCompletion K v) r x
local notation "T" => fun (x : RationalGL K r) (v : I) => glCentralizer (B x v)
local notation "Z" => fun (x : RationalGL K r) => twistedCentralizer (MonoidHom.id G) (R x)
local notation "O" => fun (x : RationalGL K r) => ∀ v : I, LeftQuotient (T x v) → ℂ

/-- The finite orbital functions are evaluated on representatives. At infinity
one needs a weighted integral identity for the same quotient measure. -/
def HasLocalOrbitFactors (f : ∀ v : P, L v → ℂ) (u : ∀ v : P, (σ v).Extension → ℂ)
    (x : RationalGL K r) (U V : O x) : Prop :=
  (∀ v : P, ∀ g : L v,
    U (.inl v) (leftQuotientMap (T x (.inl v)) g) =
      u v ((sectionMap (σ v) g)⁻¹ * X v (loc x v) * sectionMap (σ v) g) ∧
    V (.inl v) (leftQuotientMap (T x (.inl v)) g) = f v (g⁻¹ * loc x v * g)) ∧
  ∀ w : NumberField.InfinitePlace K, ∀ ν : Measure (LeftQuotient (T x (.inr w))),
    ν.Regular → (∀ g, MeasurePreserving (rightTranslate (T x (.inr w)) g) ν ν) →
    (kpTraceInfiniteWeyl (x ^ n) w : ℂ) * (∫ z, U (.inr w) z ∂ν) =
      (kpTraceInfiniteWeyl x w : ℂ) * (∫ z, V (.inr w) z ∂ν)

variable {C}

theorem HasLocalOrbitFactors.factorization [LocallyCompactSpace G] [T2Space G]
    {f : ∀ v : P, L v → ℂ} {u : ∀ v : P, (σ v).Extension → ℂ}
    {x : RationalGL K r} {U V : O x} (h : C.HasLocalOrbitFactors f u x U V)
    (hr : 0 < r) (hx : IsRegularSemisimple (x ^ n)) :
    ∃ a b : NumberField.InfinitePlace K → ℂ,
      (∀ w, (kpTraceInfiniteWeyl (x ^ n) w : ℂ) * a w = (kpTraceInfiniteWeyl x w : ℂ) * b w) ∧
      ∀ (s t : LeftQuotient (Z x) → ℂ),
      HasKPRationalTensor hr.ne' x s (B x) U → HasKPRationalTensor hr.ne' x t (B x) V →
      ∀ (μ : Measure (LeftQuotient (Z x))) [IsFiniteMeasureOnCompacts μ],
      (∀ g, MeasurePreserving (rightTranslate (Z x) g) μ μ) →
      C.HasOrbitFactorization f u x hx a b (∫ z, s z ∂μ) (∫ z, t z ∂μ) := by
  obtain ⟨ν, hν, hp⟩ := exists_kpRationalOrbitPair hr.ne' x (kpRegular_of_regular_pow hx)
  let a := fun w : NumberField.InfinitePlace K => ∫ z, U (.inr w) z ∂ν (.inr w)
  let b := fun w : NumberField.InfinitePlace K => ∫ z, V (.inr w) z ∂ν (.inr w)
  refine ⟨a, b, fun w => h.2 w _ (hν (.inr w)).1 (hν (.inr w)).2, ?_⟩
  intro s t hs ht μ _ hμ
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hp s t U V hs ht μ hμ)
  let M := kpTraceWeylSupport (x ^ n) hx ∪ kpTraceWeylSupport x (kpRegular_of_regular_pow hx)
  let Y := S.toLeft ∪ M
  obtain ⟨m, hm, hn⟩ := hS (Y.disjSum Finset.univ)
    (Finset.subset_disjSum.mpr ⟨Finset.subset_union_left, Finset.subset_univ _⟩)
  refine ⟨Y, fun v => ν (.inl v), m, Finset.subset_union_right,
    fun v _ => (hν (.inl v)).1, fun v _ => (hν (.inl v)).2, ?_, ?_⟩
  · rw [hm, Finset.prod_disjSum, mul_comm _ (∏ w, a w)]
    refine congrArg (fun c' => m * ((∏ w, a w) * c')) (Finset.prod_congr rfl ?_)
    intro v _
    unfold coverOrbitalIntegral
    apply integral_congr_ae
    filter_upwards with z
    exact (congrArg (U (.inl v)) (Quotient.out_eq z).symm).trans (h.1 v (Quotient.out z)).1
  · rw [hn, Finset.prod_disjSum, mul_comm _ (∏ w, b w)]
    refine congrArg (fun c' => m * ((∏ w, b w) * c')) (Finset.prod_congr rfl ?_)
    intro v _
    unfold orbitalIntegral twistedOrbitalIntegral
    apply integral_congr_ae
    filter_upwards with z
    induction z using Quotient.inductionOn with
    | h g => exact (h.1 v g).2

local notation "D" => C.datum
local notation "ρ" => C.rationalLift
local notation "E" => (C.datum.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D ρ
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "p" => kpNumberFieldAdelicProjection D
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

local notation "W" => fun v : I => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings v)

/-- Pointwise factorization on normalized adelic representatives. -/
def IsOrbitProduct (hr : 0 < r) (x : RationalGL K r) (s : LeftQuotient (Z x) → ℂ) (U : O x) : Prop :=
  (∀ v, Measurable (U v)) ∧ ∀ᶠ S : Finset I in atTop,
    ∀ g : AdelicGL K r, (∀ v ∉ S, kpAdelicGLEval r v g ∈ W v) →
      s (leftQuotientMap (Z x) (kpOrbitNormalize (K := K) hr.ne' g)) =
        ∏ v ∈ S, U v (leftQuotientMap (T x v) (kpAdelicGLEval r v g))

variable (C)
set_option maxHeartbeats 5500000 in
/-- Compare the two expansions given pointwise products, local matching and
support control at a designated place. -/
theorem compare_of_orbit_products (hr : 0 < r) {Y : Finset P}
    {f : ∀ v : P, L v → ℂ} {u : ∀ v : P, (σ v).Extension → ℂ}
    (hm : C.HasFiniteMatching Y f u) {v : P} (hv : v ∈ Y) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
      {μ : Measure E} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure G}, μ.map (kpSplitCentreQuotientProjection D hr.ne') = ν →
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ) {V U : ℂ},
      kpTraceFiniteExpansion Δ R ν s.cut V → kpTraceFiniteExpansion Γ ((q).comp ρ) μ t.cut U →
      kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε t.f →
      (∀ y, s.full y ≠ 0 → f v (kpTracePlaceProjection v r y) ≠ 0) →
      (∀ (x : RationalGL K r) (hx : IsRegularElliptic (x ^ n)),
        ∃ F J : O x, C.HasLocalOrbitFactors f u x F J ∧
          (∀ hg : IsGoodCoverElement p (ρ (scalar 1 * x ^ n)),
            IsOrbitProduct hr x (kpTraceProjectedOrbit D ρ hρ hr.ne' C.levels C.proj 1 x hx.1 hg t.full) F) ∧
          IsOrbitProduct hr x (twistedOrbitFunction (MonoidHom.id _) (R x) s.full) J) →
      U = V := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ μ _ _ ν hμ s t V U hV hU hanti hs hf
  have hA (z : rootsOfUnity n K) : z ^ n = 1 := Subtype.ext z.property
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D C.levels C.proj
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr.ne'
  let := hq.locallyCompactSpace
  let := _root_.Topology.IsOpenQuotientMap.secondCountableTopology hq
  let : T2Space G :=
    (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  choose F J hF using hf
  choose a b hab using fun x hx => (hF x hx).1.factorization hr hx.1
  let A := fun x => if h : IsRegularElliptic (x ^ n) then a x h else 0
  let A' := fun x => if h : IsRegularElliptic (x ^ n) then b x h else 0
  refine C.compare_expansions hr hm hv A A' ?_ hμ s t hV hU hanti hs ?_
  · intro x hx
    simpa only [A, A', dite_eq_left hx] using (hab x hx).1
  intro x hx hg d
  let := d.rightInvariant
  let := d.orbital_compatible.regular.toIsFiniteMeasureOnCompacts
  have ht := KPTraceCentralTest.compact_projected D ρ hρ hr C.levels C.proj hA t x hx hg
  have hl := s.compact_linear hr x (kpRegular_of_regular_pow hx.1)
  simp only [A, A', dite_eq_left hx]
  exact (hab x hx).2 _ _ ⟨ht, (hF x hx).2.1 hg⟩ ⟨hl, (hF x hx).2.2⟩ d.orbital
    d.orbital_compatible.right_invariant

end KPTraceCoverData
end Langlands.KazhdanPatterson
