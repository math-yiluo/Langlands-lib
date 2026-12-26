import Langlands.Endoscopy.CoTempered.FlagRectangle
import Langlands.Endoscopy.CoTempered.FlagChain
import Langlands.Endoscopy.CoTempered.FlagImaginary

/-! # Comparing the six integrals of one rational Levi model -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Filter _root_.Topology

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace IntegralDiagram
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
    (Y : IntegralDiagram.{g,r} b k K)

/-- The actual denominators of the two composites in the common charts. -/
def denominators (p : Parameters b k) : ℂ :=
  (Y.reorder.rational.den p * Y.long.rational.den p * Y.bottom.rational.den p) *
  (Y.sorted.rational.den p * Y.reorder'.rational.den p * Y.long'.rational.den p)

theorem continue_paths (h : OffZeros (fun p => (∀ i, (p i).re = 0) →
    Y.denominators p ≠ 0 → (Y.upper.rectangle p).leftPath = (Y.upper.rectangle p).rightPath))
    (p : Parameters b k) (hp : Y.denominators p ≠ 0) :
    (Y.upper.rectangle p).leftPath = (Y.upper.rectangle p).rightPath := by
  obtain ⟨d, hd, hn, hi⟩ := h
  unfold denominators at hp
  have l := Y.bottom.rational.cleared.comp (Y.long.rational.cleared.comp
    Y.reorder.rational.cleared Y.upper.models.admOne) Y.upper.models.admZero
  have r := Y.long'.rational.cleared.comp (Y.reorder'.rational.cleared.comp
    Y.sorted.rational.cleared Y.upper.models.admTwo') Y.upper.models.admOne'
  apply l.eq_of_imaginary r
    ((Y.reorder.rational.analytic.mul Y.long.rational.analytic).mul Y.bottom.rational.analytic)
    ((Y.sorted.rational.analytic.mul Y.reorder'.rational.analytic).mul Y.long'.rational.analytic)
    hd hn _ p (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)
  exact fun q hq he hl hr => hi q he hq (mul_ne_zero hl hr)

/-- Each continued arrow can be tested at a different point of the line. -/
def MeetsLine (e : Fin k → ℝ) : Prop :=
  (∃ s, Y.reorder.rational.den (exponents b e s) ≠ 0) ∧
  (∃ s, Y.long.rational.den (exponents b e s) ≠ 0) ∧
  (∃ s, Y.bottom.rational.den (exponents b e s) ≠ 0) ∧
  (∃ s, Y.sorted.rational.den (exponents b e s) ≠ 0) ∧
  (∃ s, Y.reorder'.rational.den (exponents b e s) ≠ 0) ∧
  (∃ s, Y.long'.rational.den (exponents b e s) ≠ 0)

theorem regular_line {e : Fin k → ℝ} (h : Y.MeetsLine e) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), Y.denominators (exponents b e s) ≠ 0 := by
  have hn : ∀ {d : Parameters b k → ℂ}, AnalyticOnNhd ℂ d Set.univ →
      (∃ s, d (exponents b e s) ≠ 0) → ∀ᶠ s in 𝓝[≠] (0 : ℂ), d (exponents b e s) ≠ 0 := by
    rintro d hd ⟨z,hz⟩
    have he : AnalyticOnNhd ℂ (exponents b e) Set.univ := by
      intro s _
      apply analyticAt_pi_iff.mpr
      rintro (i | j)
      · exact (analyticAt_id.add analyticAt_const).sub analyticAt_const
      · exact analyticAt_const
    have ha := hd.comp he (Set.mapsTo_univ _ _)
    apply (ha 0 trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h₀
    exact hz (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) h₀ (Set.mem_univ z))
  obtain ⟨ha,hb,hc,hs,ha',hb'⟩ := h
  filter_upwards [hn Y.reorder.rational.analytic ha, hn Y.long.rational.analytic hb,
    hn Y.bottom.rational.analytic hc, hn Y.sorted.rational.analytic hs,
    hn Y.reorder'.rational.analytic ha', hn Y.long'.rational.analytic hb'] with z a b₀ c s a' b'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero a b₀) c) (mul_ne_zero (mul_ne_zero s a') b')

end IntegralDiagram
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k}
  {ρ : MatrixRepresentation G (Fin N)}

open BlockOrders
universe w

open Reversal
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}

namespace FlagTorus.Frame.Rectangle
open FlagLiftProducts Filter _root_.Topology
variable {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
  (L : H.diagram.Chambers)

local notation "Y" => H.diagram
local notation "P₂" => (Y).P₂
local notation "P₁" => (Y).P₁
local notation "P₀" => (Y).P₀
local notation "U₂" => (P₂).translate (Y).w₂
local notation "U₁" => (Y).wP₁
local notation "U₀" => (Y).wP₀

theorem reorder_apply (p : Parameters b k) (v : π) : (Y).reorder.change.identify p v = v := rfl
theorem long_apply (p : Parameters b k) (v : π) : (Y).long.change.identify p v = v := rfl
theorem base_apply (p : Parameters b k) (v : π) : (Y).bottom.change.identify p v = v := rfl
theorem other_apply (p : Parameters b k) (v : π) : (Y).long'.change.identify p v = v := rfl

/-- All six vertices use the original inducing carrier. Even on the
changed top chart the identification is the identity on this carrier. -/
def chains (p : Parameters b k) : Chains π ((Y).upper.rectangle p) where
  X₂ := ⟨(P₂).D, (P₂).mixedRep p, Representation.Equiv.refl _⟩
  X₁ := ⟨(P₁).D, (P₁).mixedRep p, Representation.Equiv.refl _⟩
  X₀ := ⟨(P₀).D, (P₀).mixedRep p, Representation.Equiv.refl _⟩
  Y₂ := ⟨(U₂).D, (U₂).mixedRep p, Representation.Equiv.refl _⟩
  Y₁ := ⟨(U₁).D, (U₁).mixedRep p, Representation.Equiv.refl _⟩
  Y₀ := ⟨(U₀).D, (U₀).mixedRep p, Representation.Equiv.refl _⟩
  a := .ofIdentity (Y).reorder.change.w ((Y).reorder.change.identify p) (fun _ => rfl)
    (L.a.J p) (L.a.κ p)
  b := .ofIdentity (Y).long.change.w ((Y).long.change.identify p) (fun _ => rfl)
    (L.b₀.J p) (L.b₀.κ p)
  c := .ofIdentity (Y).bottom.change.w ((Y).bottom.change.identify p) (fun _ => rfl)
    (L.c.J p) (L.c.κ p)
  s := .ofIdentity (Y).sorted.change.w ((Y).sorted.change.identify p) ((Y).topId p)
    (L.s.J p) (L.s.κ p)
  a' := .ofIdentity (Y).reorder'.change.w ((Y).reorder'.change.identify p) (H.right_apply p)
    (L.a'.J p) (L.a'.κ p)
  b' := .ofIdentity (Y).long'.change.w ((Y).long'.change.identify p) (fun _ => rfl)
    (L.b'.J p) (L.b'.κ p)
  rep := H.product

/-- With one family at the initial flag, unit vertical factors and the
same left factor for the two reflections, the direct comparison is automatic. -/
theorem tests (p : Parameters b k)
    (hJ : L.a.J p = L.s.J p)
    (ha : L.a.κ p = 1) (hb : L.b₀.κ p = 1) (ha' : L.a'.κ p = 1) (hb' : L.b'.κ p = 1)
    (hc : L.c.κ p = L.s.κ p)
    (h₁ : (H.chains L p).a.Tests (H.chains L p).b)
    (h₂ : ((H.chains L p).a.through (H.chains L p).b).Tests (H.chains L p).c)
    (h₃ : (H.chains L p).s.Tests (H.chains L p).a')
    (h₄ : ((H.chains L p).s.through (H.chains L p).a').Tests (H.chains L p).b') :
    (H.chains L p).Tests := by
  refine ⟨h₁,h₂,h₃,h₄,?_,?_⟩
  · change L.c.κ p * (L.b₀.κ p * L.a.κ p) = L.b'.κ p * (L.a'.κ p * L.s.κ p)
    rw [ha, hb, ha', hb', hc, one_mul, one_mul, one_mul, mul_one]
  · exact congrArg (fun R : SameLeviFamily (P₂).D.M ((P₂).mixedRep p) =>
      R (P₂).D.toLevi (H.chains L p).left.a.pullback) hJ

theorem compare (p : Parameters b k) (h : L.Agrees p) (ht : (H.chains L p).Tests) :
    ((Y).upper.rectangle p).leftPath = ((Y).upper.rectangle p).rightPath := by
  obtain ⟨ha,hb,hc,hs,ha',hb'⟩ := h
  refine (H.chains L p).paths normalizedProductOn ht
    (ha.trans (congrArg WeylValue.op ?_)) (hb.trans (congrArg WeylValue.op ?_))
    (hc.trans (congrArg WeylValue.op ?_)) (hs.trans (congrArg WeylValue.op ?_))
    (ha'.trans (congrArg WeylValue.op ?_)) (hb'.trans (congrArg WeylValue.op ?_))
  · exact (H.chains L p).a.weyl_eq ((Y).reorder.change.targetEquiv p)
      (fun f x => H.reorder_apply p (f.1.1 x))
  · exact (H.chains L p).b.weyl_eq ((Y).long.change.targetEquiv p)
      (fun f x => H.long_apply p (f.1.1 x))
  · exact (H.chains L p).c.weyl_eq ((Y).bottom.change.targetEquiv p)
      (fun f x => H.base_apply p (f.1.1 x))
  · exact (H.chains L p).s.weyl_eq ((Y).sorted.change.targetEquiv p)
      (fun f x => (Y).topId p (f.1.1 x))
  · exact (H.chains L p).a'.weyl_eq ((Y).reorder'.change.targetEquiv p)
      (fun f x => H.right_apply p (f.1.1 x))
  · exact (H.chains L p).b'.weyl_eq ((Y).long'.change.targetEquiv p)
      (fun f x => H.other_apply p (f.1.1 x))

theorem paths (h : OffZeros (fun p => (∀ i, (p i).re = 0) →
    (Y).denominators p ≠ 0 → (H.chains L p).Tests))
    (p : Parameters b k) (hp : (Y).denominators p ≠ 0) :
    ((Y).upper.rectangle p).leftPath = ((Y).upper.rectangle p).rightPath := by
  exact (Y).continue_paths ((L.regular.and h).imp
    (fun q hq hi hd => H.compare L q hq.1 (hq.2 hi hd))) p hp

theorem punctured (h : OffZeros (fun p => (∀ i, (p i).re = 0) →
    (Y).denominators p ≠ 0 → (H.chains L p).Tests))
    (hr : (Y).MeetsLine e) (J : (Y).upper.Images e) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (J.diagram.compact.fiber z).Upper (J.bottom z) := by
  refine ((Y).regular_line hr).mono fun z hz => ?_
  have he := H.paths L h _ hz
  rw [J.restrict] at he
  intro f
  exact congrArg (fun T => T f) he

end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
