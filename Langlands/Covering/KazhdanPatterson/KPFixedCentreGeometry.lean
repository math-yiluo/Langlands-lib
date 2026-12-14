import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitProduct
import Langlands.Covering.KazhdanPatterson.KPTraceGoodCriterion

/-! # Comparing finite geometric expansions from factorizations of orbital integrals -/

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

/-- Factorizations of a covered and a linear orbital integral into their
specified local factors, with a common scalar for the quotient measure. -/
def HasOrbitFactorization (f : ∀ v : P, L v → ℂ) (u : ∀ v : P, (σ v).Extension → ℂ)
    (x : GeneralLinear r K) (hx : IsRegularSemisimple (x ^ n))
    (a b : NumberField.InfinitePlace K → ℂ) (U V : ℂ) : Prop :=
  ∃ (S : Finset P) (ν : ∀ v : P, Measure (LeftQuotient (glCentralizer (loc x v)))) (m : ℂ),
    kpTraceWeylSupport (x ^ n) hx ∪ kpTraceWeylSupport x (kpRegular_of_regular_pow hx) ⊆ S ∧
    (∀ v ∈ S, (ν v).Regular) ∧
    (∀ v ∈ S, ∀ g, MeasurePreserving (rightTranslate (glCentralizer (loc x v)) g) (ν v) (ν v)) ∧
    U = m * ((∏ w, a w) * (∏ v ∈ S, coverOrbitalIntegral (σ v) (loc x v) (X v (loc x v)) (ν v) (u v))) ∧
    V = m * ((∏ w, b w) * (∏ v ∈ S, orbitalIntegral (loc x v) (ν v) (f v)))

local notation "D" => C.datum
local notation "ρ" => C.rationalLift
local notation "E" => (C.datum.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D ρ
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "p" => kpNumberFieldAdelicProjection D
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

set_option maxHeartbeats 2600000 in
/-- The good-class criterion for the given cover, with the rational scalar
group identified using its finite components. -/
theorem good_iff (hr : 0 < r) (x : GeneralLinear r K) (hx : IsRegularElliptic x) :
    IsGoodCoverElement p (ρ x) ↔ ∃ (a : kpTraceCentralScalars Kˣ n r c) (y : GeneralLinear r K),
      x = scalar a.val * y ^ n ∧ IsRegularElliptic (y ^ n) := by
  rw [WeilHilbertSymbol.good_rational_iff_central_mul_pow hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff
      kpGoodRegularSupport hr ρ hρ x hx,
    WeilHilbertSymbol.kpTraceRationalCentralScalars_eq hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff hr ρ hρ]

set_option maxHeartbeats 4500000 in
/-- Equality of finite regular elliptic expansions from local matching,
support control at one place, and factorizations of both orbital integrals. -/
theorem compare_expansions (hr : 0 < r) {B : Finset P}
    {f : ∀ v : P, L v → ℂ} {u : ∀ v : P, (σ v).Extension → ℂ}
    (hm : C.HasFiniteMatching B f u) {v : P} (hv : v ∈ B)
    (a b : GeneralLinear r K → NumberField.InfinitePlace K → ℂ)
    (hi : ∀ x : GeneralLinear r K, IsRegularElliptic (x ^ n) → ∀ w,
      (kpTraceInfiniteWeyl (x ^ n) w : ℂ) * a x w = (kpTraceInfiniteWeyl x w : ℂ) * b x w) :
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
      (∀ (x : RationalGL K r) (hx : IsRegularElliptic (x ^ n))
        (hg : IsGoodCoverElement p (ρ (scalar 1 * x ^ n)))
        (d : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν),
          C.HasOrbitFactorization f u x hx.1 (a x) (b x)
            (∫ z, kpTraceProjectedOrbit D ρ hρ hr.ne' C.levels C.proj 1 x hx.1 hg t.full z ∂d.orbital)
            (∫ z, twistedOrbitFunction (MonoidHom.id _) (R x) s.full z ∂d.orbital)) →
      U = V := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ μ _ _ ν hμ s t V U hV hU hanti hs hf
  have hA (z : rootsOfUnity n K) : z ^ n = 1 := Subtype.ext z.property
  have hS := WeilHilbertSymbol.kpTraceRationalCentralScalars_eq hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff hr ρ hρ
  apply kpTrace_finite_comparison D ρ hρ hr C.levels C.proj hA hζ C.ε hS
    (fun x hx => (C.good_iff hr x hx).mp) hμ s t hV hU hanti
  · exact fun _ hx he d => hm.exceptional hv hs hx he d.orbital
  intro x hx
  have hg : IsGoodCoverElement p (ρ (scalar 1 * x ^ n)) := by
    rw [map_one, one_mul]
    exact (C.good_iff hr _ hx).mpr ⟨1, x, by simp, hx⟩
  refine ⟨hg, fun d => ?_⟩
  obtain ⟨S, m, z, hS', hr', ht, hu, hl⟩ := hf x hx hg d
  exact hu.trans ((congrArg (z * ·) (hm.product x hx.1 S hS' m hr' ht (a x) (b x) (hi x hx))).trans hl.symm)

end KPTraceCoverData
end Langlands.KazhdanPatterson
