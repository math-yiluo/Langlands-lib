import Langlands.Endoscopy.CoTempered.FlagFamily
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentWeakIntegral

/-! # Testing both standard integrals on the common maximal radical -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed Filter _root_.Topology MeasureTheory
open HarmonicAnalysis.SmoothWeakIntegral

universe g r m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {N : Subgroup G} [MeasurableSpace N] {μ : Measure N}

namespace StandardIntegral
variable {D E : Parabolic G} {w : Lift D E} {π : SmoothRep.{0,g,r} ℂ D.M}
  {L : Subgroup G} {σ : SmoothRep.{0,g,m} ℂ L}

/-- The concrete quotient measure comes from `N`. The change on the
inducing vectors intertwines along a continuous homomorphism of Levis. -/
structure Radical (J : StandardIntegral w π) (μ : Measure N) (σ : SmoothRep.{0,g,m} ℂ L)
    (t : π →ₗ[ℂ] σ) where
  incl : N ≤ E.N
  [meas : MeasurableSpace w.domain]
  [borel : BorelSpace w.domain]
  measure : MeasurePreserving (fun u : N => (Quotient.mk _ (Subgroup.inclusion incl u) : w.domain))
    μ J.measure
  φ : D.M →* L
  cont : Continuous φ
  action : ∀ x v, t (π.representation x v) = σ.representation (φ x) (t v)

namespace Radical
variable {J : StandardIntegral w π} {t : π →ₗ[ℂ] σ} (A : J.Radical μ σ t)

/-- For Borel measures, equality with the pushforward suffices. -/
def ofPush [BorelSpace N] [MeasurableSpace w.domain] [BorelSpace w.domain]
    (hN : N ≤ E.N)
    (hμ : μ.map (fun u : N => (Quotient.mk _ (Subgroup.inclusion hN u) : w.domain)) = J.measure)
    (φ : D.M →* L) (hc : Continuous φ)
    (ht : ∀ x v, t (π.representation x v) = σ.representation (φ x) (t v)) :
    J.Radical μ σ t where
  incl := hN
  measure := ⟨(continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk
    (fun u : N => hN u.property))).measurable, hμ⟩
  φ := φ
  cont := hc
  action := ht

include A in
/-- Pull back the scalar integrals first. This requires no extension of
integration to arbitrary linear functionals on the inducing space. -/
theorem integral (f : D.sections π.representation) :
    HasIntegral σ.representation μ (fun u : N => t (f.1.1 (w.rep⁻¹ * u.val)))
      (t ((J.weyl f).1.1 1)) := by
  let := A.meas
  let := A.borel
  let T : π.representation.IntertwiningMap (σ.representation.comp A.φ) :=
    ⟨t, fun x => LinearMap.ext (A.action x)⟩
  obtain ⟨F,hF,h⟩ := J.realizes f 1
  have H : HasIntegral π.representation μ (fun u : N => f.1.1 (w.rep⁻¹ * u.val))
      ((J.weyl f).1.1 1) := by
    let q : N → w.domain := fun u => Quotient.mk _ (Subgroup.inclusion A.incl u)
    have he : (fun u : N => f.1.1 (w.rep⁻¹ * u.val)) = fun u => F (q u) := by
      funext u
      dsimp only [q]
      rw [hF, mul_one]
      rfl
    rw [he]
    have hq : MeasurePreserving q μ J.measure := A.measure
    intro ℓ
    refine ⟨hq.integrable_comp_of_integrable (h ℓ).1, ?_⟩
    have hm := (h ℓ).1.aestronglyMeasurable
    rw [← hq.map_eq] at hm
    rw [← integral_map hq.measurable.aemeasurable hm, hq.map_eq]
    exact (h ℓ).2
  exact H.map_of_comp A.φ A.cont T

include A in
theorem scaled {a : ℂ} (ha : a ≠ 0) {g : G} (hg : w.rep = g)
    (f : D.sections π.representation) {v : σ} (hv : v = a • t ((J.weyl f).1.1 1)) :
    HasIntegral σ.representation μ (fun u : N => t (f.1.1 (g⁻¹ * u.val))) (a⁻¹ • v) := by
  rw [← hg, hv, inv_smul_smul₀ ha]
  exact A.integral f

end Radical
end StandardIntegral

namespace Series.IntegralData
variable {A B : Series.{g,r,0} (Parameters b k) K} (I : A.IntegralData B)
  {L : Subgroup G} {σ : SmoothRep.{0,g,m} ℂ L} {p : Parameters b k}

/-- The actual value of the continued map in the initial chamber, after
applying the target inducing identification. -/
theorem radical (hp : A.χ p ∈ I.Ω) {l : A.A →ₗ[ℂ] σ} {r : B.A →ₗ[ℂ] σ}
    (C : (I.J ⟨_,hp⟩).Radical μ σ l) (tr : ∀ v, r (I.change.identify p v) = l v)
    {g : G} (hg : I.change.w.rep = g) {d : ℂ} (hd : d ≠ 0) (hs : I.scalar ⟨_,hp⟩ = d)
    (f : (A.induced p).Sec) :
    HasIntegral σ.representation μ (fun u : N => l (f.1.1 (g⁻¹ * u.val)))
      (d⁻¹ • r ((I.arrow p f).1.1 1)) := by
  refine C.scaled hd hg f ?_
  let v : A.A := ((I.J ⟨_,hp⟩).weyl f).1.1 1
  refine (congrArg (fun y : (B.induced p).Sec => r (y.1.1 1)) (I.integral p hp f)).trans ?_
  change r (I.scalar ⟨_,hp⟩ • I.change.identify p v) = d • l v
  exact (map_smul r _ _).trans (congrArg₂ (fun (z : ℂ) (x : σ) => z • x) hs (tr v))

end Series.IntegralData

namespace Mixed.IntegralDiagram
variable {Y : IntegralDiagram.{g,r} b k K} {e : Fin k → ℝ} {J : Y.upper.Images e}
  {P L : Subgroup G} {O : OuterParabolic P L N} {R : Reflection O} {s : ℂ}
  (C : ChamberCoordinates.{g,r,m,n} J.diagram R s)

/-- Individual convergence data at one parameter of the exponent line.
Both measures are tested against the very same measure on the radical. -/
structure Convergence (C : ChamberCoordinates.{g,r,m,n} J.diagram R s)
    (μ : Measure N) (a d : ℂ) where
  maximal : StandardIntegral J.w (J.I.twisted s)
  maximalRadical : maximal.Radical μ C.π C.outer.toLinearMap
  maximalLift : J.w.rep = R.w
  maximalValue : ∀ f, (J.maximal s f).1.1 1 = a • (maximal.weyl f).1.1 1
  region : Y.P₀.χ (exponents b e s) ∈ Y.bottom.Ω
  refinedRadical : (Y.bottom.J ⟨_,region⟩).Radical μ C.σ C.left
  refinedLift : Y.bottom.change.w.rep = R.w
  identify : ∀ v, C.right (Y.bottom.change.identify (exponents b e s) v) = C.left v
  multiplier : Y.bottom.scalar ⟨_,region⟩ = d

namespace Convergence
variable {C} {a d : ℂ} (H : Convergence (Y := Y) (J := J) C μ a d)

include H in
theorem flat (ha : a ≠ 0) (hd : d ≠ 0) : C.FlatIntegrals μ (J.bottom s) a d := by
  constructor
  · intro f
    let h := J.I.chart 0 s f
    refine H.maximalRadical.scaled ha H.maximalLift h ?_
    change C.outer ((J.maximal s h).1.1 1) = a • C.outer ((H.maximal.weyl h).1.1 1)
    exact (congrArg C.outer (H.maximalValue h)).trans
      (map_smul C.outer a ((H.maximal.weyl h).1.1 1))
  · intro f
    exact Y.bottom.radical H.region H.refinedRadical H.identify H.refinedLift hd H.multiplier
      (J.diagram.left.P₀.chart 0 s f)

end Convergence
end Mixed.IntegralDiagram

namespace Mixed.UpperSeries.Images.Comparison
open Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart

universe z

/-- Produce the neighborhood of flat tests from the standard integrals
and their two quotient measures. -/
def ofStandard {X : StarFactors.{z}} {Y : IntegralDiagram.{g,r} X.b k K} {e : Fin k → ℝ}
    (J : Y.upper.Images e) {P L : Subgroup G} {O : OuterParabolic P L N} (R : Reflection O)
    [BorelSpace N] [MeasurableSpace R.maximalDomain] [BorelSpace R.maximalDomain]
    [MeasurableSpace R.refinedDomain] [BorelSpace R.refinedDomain]
    (μN : Measure N) [μN.IsHaarMeasure] (μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
    {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
    (inv : G → InversionFields X.ψF)
    (hw : J.w.rep = R.w) (hM : Y.P₀.D.M = R.fine.M) (hc : IsClosed (R.fine.M : Set G))
    (hm : J.I.ClearedValues (J.I.translate J.w) J.maximal)
    (hr : J.I.RegularMap (J.I.translate J.w) J.maximal) (x : ℂ)
    (h : ∀ᶠ s in 𝓝 x,
      let a := X.maximalMultiplier μ τ (inv R.w) s
      let d := X.refinedMultiplier μ τ (inv R.w) s
      a ≠ 0 → d ≠ 0 → ∃ C : ChamberCoordinates.{g,r,m,n} J.diagram R s,
        Nonempty (IntegralDiagram.Convergence (Y := Y) (J := J) C μN a d)) :
    Comparison.{g,r,z,m,n} X J where
  P := P
  M := L
  N := N
  outer := O
  R := R
  lift := hw
  levi := hM
  closed := hc
  μN := μN
  μ := μ
  d := d
  τ := τ
  inv := inv
  clear := hm
  regular := hr
  point := x
  integrals := by
    filter_upwards [h] with s hs
    dsimp only
    intro ha hd
    obtain ⟨C,⟨H⟩⟩ := hs ha hd
    exact ⟨C, H.flat ha hd⟩

end Mixed.UpperSeries.Images.Comparison
end Langlands.Endoscopy.CoTempered.MainDiagram
