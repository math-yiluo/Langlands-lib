import Langlands.Endoscopy.CoTempered.FlagVolumes
import Langlands.Endoscopy.CoTempered.MixedLineProof

/-! # Continuing the reordering square on the ray through the marked exponent -/

noncomputable section
open Filter _root_.Topology
local notation "LineChamber" =>
  (fun U : Set ℂ => ∀ᶠ n : ℕ in atTop, ∀ᶠ s in 𝓝[≠] (n : ℂ), s ∈ U)

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed
universe g r
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B A' B' : Series.{g,r,0} (Parameters b k) K}
  {m : Parameters b k} {d : Parameters b k → ℂ}

namespace Mixed

/-- Scale every exponent, including the residual exponents. -/
def radial (m : Parameters b k) (z : ℂ) := z • m

theorem radial_one (m : Parameters b k) : radial m 1 = m := one_smul _ _

theorem radial_entire (m : Parameters b k) : AnalyticOnNhd ℂ (radial m) Set.univ := by
  intro z _
  apply analyticAt_pi_iff.mpr
  intro i
  exact analyticAt_id.mul analyticAt_const

/-- Intersect any open part of the ray with the regular set of a
denominator which is nonzero at the marked exponent. -/
theorem radial_regular {P : Parameters b k → Prop}
    (hd : AnalyticOnNhd ℂ d Set.univ) (hm : d m ≠ 0)
    (h : ∃ z : ℂ, ∀ᶠ t in 𝓝 z, P (radial m t)) :
    ∃ z : ℂ, ∀ᶠ t in 𝓝 z, P (radial m t) ∧ d (radial m t) ≠ 0 := by
  obtain ⟨z,hz⟩ := h
  have he := hd.comp (radial_entire m) (Set.mapsTo_univ _ _)
  have hn : ∃ t : ℂ, (∀ᶠ u in 𝓝 t, P (radial m u)) ∧ d (radial m t) ≠ 0 := by
    by_contra! h₀
    apply hm
    have hv := he.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0 : ℂ))
      analyticOnNhd_const isPreconnected_univ (Set.mem_univ z)
      (hz.eventually_nhds.mono fun u hu => h₀ u hu) (Set.mem_univ 1)
    simpa only [Function.comp_apply, radial_one] using hv
  obtain ⟨t,ht,hn⟩ := hn
  exact ⟨t,ht.and ((he t (Set.mem_univ _)).continuousAt.eventually_ne hn)⟩

end Mixed

namespace Series
variable {L : ∀ p, (A.induced p).act.IntertwiningMap (B.induced p).act}
  {R : ∀ p, (A'.induced p).act.IntertwiningMap (B'.induced p).act}

/-- Clear coefficients in compact coordinates based at the mark. -/
theorem cleared_mark (h : Cleared A.frame B.frame L d) (f : (A.induced m).Sec)
    (ℓ : Module.Dual ℂ (B.induced m).Sec) :
    ∃ n, AnalyticOnNhd ℂ n Set.univ ∧ ∀ p, d p ≠ 0 →
      d p * ℓ (B.chart p m (L p (A.chart m p f))) = n p := by
  obtain ⟨n,hn,he⟩ := h (A.chart m 0 f) (ℓ.comp (B.chart 0 m).toLinearMap)
  refine ⟨n,hn,fun p hp => ?_⟩
  have hv := he p hp
  change d p * ℓ (B.chart 0 m (B.chart p 0 (L p (A.chart 0 p (A.chart m 0 f))))) = n p at hv
  rwa [A.chart_chart, B.chart_chart] at hv

/-- Two regular arrows commute at the mark with the specified maps of
compact pictures if the square commutes in an open part of the ray. -/
theorem square_on_ray (hL : Cleared A.frame B.frame L d) (hR : Cleared A'.frame B'.frame R d)
    (hd : AnalyticOnNhd ℂ d Set.univ) (hm : d m ≠ 0)
    (a : (A'.induced m).Sec →ₗ[ℂ] (A.induced m).Sec)
    (b₁ : (B'.induced m).Sec →ₗ[ℂ] (B.induced m).Sec)
    (h : ∃ z : ℂ, ∀ᶠ t in 𝓝 z, let p := radial m t
      ∀ f, b₁ (B'.chart p m (R p (A'.chart m p f))) = B.chart p m (L p (A.chart m p (a f))))
    (f : (A'.induced m).Sec) : b₁ (R m f) = L m (a f) := by
  obtain ⟨z,hz⟩ := radial_regular (P := fun p =>
    ∀ f, b₁ (B'.chart p m (R p (A'.chart m p f))) = B.chart p m (L p (A.chart m p (a f)))) hd hm h
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  obtain ⟨n,hn,ne⟩ := cleared_mark (A := A) (B := B) hL (a f) ℓ
  obtain ⟨q,hq,qe⟩ := cleared_mark (A := A') (B := B') hR f (ℓ.comp b₁)
  have eq : (q ∘ radial m) =ᶠ[𝓝 z] (n ∘ radial m) := by
    filter_upwards [hz] with t ht
    simp only [Function.comp_apply, ← qe _ ht.2, ← ne _ ht.2, LinearMap.comp_apply, ht.1 f]
  have he := (hq.comp (radial_entire m) (Set.mapsTo_univ _ _)).eqOn_of_preconnected_of_eventuallyEq
    (hn.comp (radial_entire m) (Set.mapsTo_univ _ _)) isPreconnected_univ (Set.mem_univ z) eq
    (Set.mem_univ 1)
  apply mul_left_cancel₀ hm
  simpa only [Function.comp_apply, radial_one, ← qe m hm, ← ne m hm, LinearMap.comp_apply,
    chart_self] using he

end Series
end Langlands.Endoscopy.CoTempered.MainDiagram

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Mixed BlockOrders
universe g r
variable {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  {K : OpenSubgroup G} {b : ℕ+} {k N : ℕ} {m : Parameters b k}
  {A B : Series.{g,r,0} (Parameters b k) K} {labels : Fin N → Coordinate b k}
  {Ω : Set (unramifiedCharacters A.ν)} {d : unramifiedRegularFunctions A.ν}
  {s t : Fin N → ℤ}

omit [NonarchimedeanGroup G] in
/-- Coordinate positivity keeps a whole punctured disk in the initial set
at each sufficiently large integral multiple of the exponent. -/
theorem Mixed.RayChamber.radialLine (h : RayChamber labels s t A Ω d)
    (ha : A.EntireTwists) (hne : ∃ z, d.val (A.χ (radial m z)) ≠ 0)
    (hs : ∀ i j, Crossing s t i j → ((labels j).weight m).re < ((labels i).weight m).re) :
    LineChamber {z | A.χ (radial m z) ∈ Ω} := by
  obtain ⟨U,ho,hr,he⟩ := h
  have hd := (ha.regular d).comp (radial_entire m) (Set.mapsTo_univ _ _)
  filter_upwards [hr m hs 0] with n hn
  have hu : radial m (n : ℂ) ∈ U := by simpa only [radial, Nat.cast_smul_eq_nsmul, add_zero] using hn
  have mem := (radial_entire m (n : ℂ) trivial).continuousAt.eventually (ho.eventually_mem hu)
  have ne : ∀ᶠ z in 𝓝[≠] (n : ℂ), d.val (A.χ (radial m z)) ≠ 0 := by
    apply (hd (n : ℂ) trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h₀
    obtain ⟨z,hz⟩ := hne
    exact hz (hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) h₀ (Set.mem_univ z))
  filter_upwards [mem.filter_mono nhdsWithin_le_nhds,ne] with z hz hd'
  exact (he _).mpr ⟨hz,hd'⟩

theorem Series.IntegralData.sourceChart_ray [LocallyCompactSpace G] {T : A.NormChart}
    (h : T = A.normChart) (I : (A.withChart T).IntegralData B)
    (hr : LineChamber {z | T.χ (radial m z) ∈ I.Ω}) :
    LineChamber {z | A.χ (radial m z) ∈ (I.sourceChart h).Ω} := by
  subst T
  exact hr

end Langlands.Endoscopy.CoTempered.MainDiagram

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
  {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)}

open BlockOrders
universe w

open Reversal
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
open OrderedSubgroupFactorization Haar QuotientIntegration
namespace FlagTorus.Frame.Rectangle
variable {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

local notation "Q₂" => FlagRanks.Pair.sorted labels e pos inj
local notation "W₂" => D.reflect hG π (Q₂).source

open private right_step from Langlands.Endoscopy.CoTempered.FlagRectangle

local notation "rhs" => Frame.right C H.sorted H.middle H.reorder'
local notation "lhs" => Frame.left C H.sorted H.middle H.reorder
local notation "m₀" => exponents b e 0
local notation "P₂" => (D.node hG π (Q₂).source).series C
local notation "P₂'" => (D.other hG π C (Q₂).source).series C

theorem leftRay (hn : ∃ z, H.reorder.den.val ((P₂).χ (radial m₀ z)) ≠ 0) :
    LineChamber {z | H.diagram.P₂.χ (radial m₀ z) ∈ H.diagram.reorder.Ω} := by
  have ha := B.admissible hG (Q₂).source D.δ π H.admissible
  have hl := B.finiteLength hG (Q₂).source D.δ π H.length
  refine ((lhs).chamber e (.inl .left) ha hl).radialLine (m := m₀)
    ((lhs).integral e (.inl .left) ha hl).entire hn ?_
  intro i j h
  exact ((reorder_inversion _ _ (fun i => (labels i).bounds) i j).mp h).1

theorem rightRay (hn : ∃ z, H.reorder'.den.val ((P₂').χ (radial m₀ z)) ≠ 0) :
    LineChamber {z | (H.diagram.P₂.translate H.diagram.w₂).χ (radial m₀ z) ∈
      H.diagram.reorder'.Ω} := by
  have ha := ((W₂).move C).admissible (B.admissible hG (Q₂).source D.δ π H.admissible)
  have hl := ((W₂).move C).finiteLength (B.finiteLength hG (Q₂).source D.δ π H.length)
  refine Series.IntegralData.sourceChart_ray (m := m₀) ((W₂).chart_eq C)
    ((rhs).integral e right_step ha hl) ?_
  refine ((rhs).chamber e right_step ha hl).radialLine (m := m₀)
    ((rhs).integral e right_step ha hl).entire hn ?_
  intro i j h
  change exponent (relabel labels) e j < exponent (relabel labels) e i
  rw [exponent_eq]
  exact ((reorder_inversion _ _ (fun i => (labels i).bounds) i j).mp h).1

end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
