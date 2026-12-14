import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarMatch
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteComparison
import Langlands.Covering.KazhdanPatterson.KPTraceWeylProduct
import Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit
import Langlands.Covering.KazhdanPatterson.KPTraceCommutingEllipticity

/-! # The finite orbital factors of a fixed-centre comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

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


/-- Match pointwise on the designated set and by orbital integrals elsewhere.
The functions here are the factors after central averaging. -/
def HasFiniteMatching (B : Finset P) (f : ∀ v : P, L v → ℂ) (u : ∀ v : P, (σ v).Extension → ℂ) : Prop :=
  (∀ v ∈ B, IsKPPowerMatch (kpFinitePlace_natCast_ne_zero v) (κ v) (H v) c (f v) (u v)) ∧
  ∀ v ∉ B, ∀ x : L v, IsRegularSemisimple (x ^ n) →
    KPHeckeIntegralIdentity (σ v) (f v) (u v) x (X v x)

variable {C}

/-- One pointwise factor forces all exceptional linear integrands to vanish.
Only a support implication is needed on the adelic function. -/
theorem HasFiniteMatching.exceptional
    {B : Finset P} {f : ∀ v : P, L v → ℂ} {u : ∀ v : P, (σ v).Extension → ℂ}
    (hm : C.HasFiniteMatching B f u) {v : P} (hv : v ∈ B)
    {s : G → ℂ} (hs : ∀ y, s y ≠ 0 → f v (kpTracePlaceProjection v r y) ≠ 0)
    {x : RationalGL K r} (hx : IsRegularElliptic x) (he : ¬ IsRegularElliptic (x ^ n))
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) (R x)))) :
    orbitalIntegral (R x) ν s = 0 := by
  unfold orbitalIntegral twistedOrbitalIntegral
  refine (integral_congr_ae (g := fun _ => (0 : ℂ))
    (Filter.Eventually.of_forall fun q => ?_)).trans (integral_zero _ _)
  induction q using Quotient.inductionOn with
  | h y =>
    change s (y⁻¹ * R x * y) = 0
    by_contra hy
    have hr := (hm.1 v hv).1 _ (hs _ hy)
    let p := kpTracePlaceProjection v r
    have hp : p (R x) = loc x v := kpAdelicGLEval_rational r (.inl v) x
    have eq : (p y⁻¹ * p (R x) * p y) ^ n = (p y)⁻¹ * p (R x) ^ n * p y := by
      rw [map_inv]
      simpa only [inv_inv] using (conj_pow (a := (p y)⁻¹) (b := p (R x)) (i := n))
    change IsRegularSemisimple (p (y⁻¹ * R x * y) ^ n) at hr
    rw [map_mul, map_mul, eq, isRegularSemisimple_conj_iff, hp, ← map_pow] at hr
    apply he
    apply kpTrace_elliptic_power hx
    change ((x ^ n).val.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion)).charpoly.Separable at hr
    rwa [Matrix.charpoly_map, Polynomial.separable_map] at hr

set_option maxHeartbeats 1300000 in
/-- For a regular power the finite orbital integrals use the same local
quotient measures on both sides. Matching at infinity then cancels all
Weyl factors on a finite set containing the two discriminant supports. -/
theorem HasFiniteMatching.product
    {B : Finset P} {f : ∀ v : P, L v → ℂ} {u : ∀ v : P, (σ v).Extension → ℂ}
    (hm : C.HasFiniteMatching B f u)
    (x : GeneralLinear r K) (hx : IsRegularSemisimple (x ^ n))
    (S : Finset P) (hs : kpTraceWeylSupport (x ^ n) hx ∪
      kpTraceWeylSupport x (kpRegular_of_regular_pow hx) ⊆ S)
    (ν : ∀ v : P, Measure (LeftQuotient (glCentralizer (loc x v))))
    (hr : ∀ v ∈ S, (ν v).Regular)
    (ht : ∀ v ∈ S, ∀ g, MeasurePreserving (rightTranslate (glCentralizer (loc x v)) g) (ν v) (ν v))
    (a b : NumberField.InfinitePlace K → ℂ)
    (hi : ∀ w, (kpTraceInfiniteWeyl (x ^ n) w : ℂ) * a w = (kpTraceInfiniteWeyl x w : ℂ) * b w) :
    (∏ w, a w) * (∏ v ∈ S, coverOrbitalIntegral (σ v) (loc x v) (X v (loc x v)) (ν v) (u v)) =
      (∏ w, b w) * (∏ v ∈ S, orbitalIntegral (loc x v) (ν v) (f v)) := by
  apply kpTrace_matching_product hx (kpRegular_of_regular_pow hx) S hs a b _ _ hi
  intro v hv
  have hreg : IsRegularSemisimple ((loc x v) ^ n) := by
    rw [← map_pow]
    exact isRegularSemisimple_baseChange hx
  have h : KPHeckeIntegralIdentity (σ v) (f v) (u v) (loc x v) (X v (loc x v)) := by
    by_cases hB : v ∈ B
    · exact kpHeckeIntegralIdentity_of_pointwise (kpFinitePlace_natCast_ne_zero v) (κ v) (H v) c
        (f v) (u v) (hm.1 v hB).2 _ hreg
    · exact hm.2 v hB _ hreg
  rw [kpTraceFiniteWeyl, map_pow]
  exact h (ν v) (hr v hv) (ht v hv)

end KPTraceCoverData
end Langlands.KazhdanPatterson
