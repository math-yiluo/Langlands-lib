import Langlands.Endoscopy.CoTempered.FlagCoupling
import Langlands.Endoscopy.CoTempered.MixedLineProof

/-! # A common initial domain for the two reflections -/

noncomputable section
open Filter _root_.Topology
open scoped NNReal
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel BlockOrders

universe g r
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false

/-- The domain contains a punctured disk about every sufficiently
large natural number. -/
def LineChamber (U : Set ℂ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᶠ s in 𝓝[≠] (n : ℂ), s ∈ U

theorem LineChamber.common {U V : Set ℂ} (hu : LineChamber U) (hv : LineChamber V) :
    ∃ x : ℂ, ∀ᶠ s in 𝓝 x, s ∈ U ∧ s ∈ V := by
  obtain ⟨n,hn,hv'⟩ := (hu.and hv).exists
  have both := hn.and hv'
  rw [eventually_nhdsWithin_iff] at both
  obtain ⟨s,hs,he⟩ := ((both.eventually_nhds.filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (n : ℂ) ≤ 𝓝 (n : ℂ))).and self_mem_nhdsWithin).exists
  refine ⟨s, ?_⟩
  filter_upwards [hs,isOpen_compl_singleton.eventually_mem he] with t ht ht'
  exact ht ht'

section
variable {G : Type g} [Group G] [TopologicalSpace G]
  {K : OpenSubgroup G} {b : ℕ+} {k N : ℕ}
  {X : Series.{g,r,0} (Parameters b k) K} {labels : Fin N → Coordinate b k}
  {Ω : Set (unramifiedCharacters X.ν)} {d : unramifiedRegularFunctions X.ν}
  {e : Fin k → ℝ}

private theorem shift (n : ℕ) : exponents b e (n : ℂ) = n • horizontal + exponents b e 0 := by
  funext i
  rcases i with i|i
  · simp [horizontal, exponents, nsmul_eq_mul]
    ring
  · simp [horizontal, exponents]

/-- In the bottom order every crossing moves strictly in the horizontal
parameter. The fixed shift gives precisely the descending exponents. -/
theorem RayChamber.bottomLine (h : RayChamber labels
    (bottom (exponent labels e) (wings labels)) (bottom (exponent labels e) (-wings labels)) X Ω d)
    (ha : X.EntireTwists) (hne : ∃ s, d.val (X.χ (exponents b e s)) ≠ 0) :
    LineChamber {s | X.χ (exponents b e s) ∈ Ω} := by
  obtain ⟨U,ho,hr,he⟩ := h
  have hp : AnalyticOnNhd ℂ (exponents b e) Set.univ := by
    intro s _
    apply analyticAt_pi_iff.mpr
    rintro (i | j)
    · exact (analyticAt_id.add analyticAt_const).sub analyticAt_const
    · exact analyticAt_const
  have hd := (ha.regular d).comp hp (Set.mapsTo_univ _ _)
  have ray := hr horizontal (fun i j h => by
    rw [Coordinate.horizontal_weight, Coordinate.horizontal_weight, neg_lt_neg_iff]
    exact_mod_cast (show (labels i).wing < (labels j).wing from
      (bottom_crossing _ _ i j).mp h)) (exponents b e 0)
  filter_upwards [ray] with n hn
  rw [← shift] at hn
  have mem := (hp (n : ℂ) trivial).continuousAt.eventually (ho.eventually_mem hn)
  have ne : ∀ᶠ s in 𝓝[≠] (n : ℂ), d.val (X.χ (exponents b e s)) ≠ 0 := by
    apply (hd (n : ℂ) trivial).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h₀
    obtain ⟨z,hz⟩ := hne
    exact hz (hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) h₀ (Set.mem_univ z))
  filter_upwards [mem.filter_mono nhdsWithin_le_nhds,ne] with s hs hne'
  exact (he _).mpr ⟨hs,hne'⟩

theorem RootDenominator.bottom_near {f : Parameters b k → ℂ} {y : Fin N → ℝ}
    (D : RootDenominator labels e (bottom y (wings labels)) (bottom y (-wings labels)) f) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), f (exponents b e s) ≠ 0 := by
  obtain ⟨l,he⟩ := D.bottomFactors
  have h := ((D.entire _ trivial).continuousAt.comp
    (Series.analytic_exponents (b := b) e).continuousAt).eventually_ne D.nonzero
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,poles_eventually_ne (l.map Euler.factor) e]
    with s hs ht
  rw [he]
  exact mul_ne_zero hs ht

end
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series.Single
open GenericIntertwining

variable {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] {K : OpenSubgroup G}
  {A : Series.{g,r,0} (Mixed.Parameters 1 0) K} {w : Lift A.D A.D} {c : ℝ≥0}
  {T : (A.translate w).NormChart}

theorem ofChart_domain (hT : T = (A.translate w).normChart)
    (I : A.IntegralData ((A.translate w).withChart T))
    (hw : I.change.w = w) (hi : ∀ p (v : A.A), I.change.identify p v = v)
    (hm : ∀ z, (I.J z).OrbitMass K c) :
    (ofChart hT I hw hi hm).integral.Ω = I.Ω := by
  subst T
  rfl

end Langlands.Endoscopy.CoTempered.MainDiagram.Series.Single

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
universe u v
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {b : ℕ+} {k N : ℕ} {labels : Fin N → Coordinate b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] {e : Fin k → ℝ}

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

open BlockOrders
universe w
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

namespace Frame.Rectangle
variable [IsAffine M.X.left] {D : Frame B} {hG : IsConnectedReductive G}
  {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)} {C : FlagCompact G}
  {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

local notation "Q₀" => FlagRanks.Pair.bottom labels e pos inj

theorem bottom_chamber : RayChamber labels (BlockOrders.bottom (exponent labels e) (wings labels))
    (BlockOrders.bottom (exponent labels e) (-wings labels)) H.diagram.P₀ H.diagram.bottom.Ω H.base.den := by
  have ha := B.admissible hG (Q₀).source D.δ π H.admissible
  have hl := B.finiteLength hG (Q₀).source D.δ π H.length
  exact (across C (Q₀) H.bottom H.base).chamber e (.inr ⟨rfl,rfl⟩) ha hl

theorem bottom_line (hne : ∃ s, H.base.den.val (H.diagram.P₀.χ (exponents b e s)) ≠ 0) :
    LineChamber {s | H.diagram.P₀.χ (exponents b e s) ∈ H.diagram.bottom.Ω} :=
  H.bottom_chamber.bottomLine H.diagram.bottom.entire hne

theorem bottom_den_factor (p : Parameters b k) :
    ∃ u : ℂ, H.diagram.bottom.rational.den p = u * H.base.den.val (H.diagram.P₀.χ p) :=
  ⟨_,rfl⟩

theorem bottom_line_of_roots (roots : RootDenominator labels e
    (BlockOrders.bottom (exponent labels e) (wings labels))
    (BlockOrders.bottom (exponent labels e) (-wings labels)) H.diagram.bottom.rational.den) :
    LineChamber {s | H.diagram.P₀.χ (exponents b e s) ∈ H.diagram.bottom.Ω} := by
  obtain ⟨s,hs⟩ := roots.bottom_near.exists
  obtain ⟨u,hu⟩ := H.bottom_den_factor (exponents b e s)
  rw [hu] at hs
  exact H.bottom_line ⟨s,right_ne_zero_of_mul hs⟩

end Frame.Rectangle

namespace Wing
local notation "e₀" => fun i : Fin 0 => (i.elim0 : ℝ)
section
variable (hG : IsConnectedReductive G) (C : FlagCompact G)
  {X : FlagSeries.{u,v} G 1 0} (R : X.Reflection) {L : Fin N → Coordinate 1 0}
  {s t : Fin N → ℤ} (d : FlagSeries.OrderedEdge hG L (R.move C) s t)
  (hs : s = bottom (exponent L (e₀)) (wings L)) (ht : t = bottom (exponent L (e₀)) (-wings L))
  (ha : X.π.IsAdmissible) (hl : X.π.HasFiniteLength)

theorem ofEdge_line : LineChamber {s | (X.series C).singleLine.χ s ∈
    (ofEdge hG C R d (.inr ⟨hs,ht⟩) ha hl).integral.Ω} := by
  subst s t
  have h := d.chamber (e₀) (.inr ⟨rfl,rfl⟩) ha hl
  obtain ⟨p,hp⟩ := d.data.regular
  obtain ⟨s,rfl⟩ := Series.singleParameter_surjective p
  have line := h.bottomLine (d.integral (e₀) (.inr ⟨rfl,rfl⟩) ha hl).entire ⟨s,hp⟩
  unfold ofEdge
  rw [Series.Single.ofChart_domain]
  exact line
end

attribute [local instance] Wing.affine
variable (W : Wing B e) (D : Frame B) (hG : IsConnectedReductive G)
  (δ : rationalCharacters W.M) (π : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))
  (C : FlagCompact G) (d : Edge W D hG δ π C) (ha : π.IsAdmissible) (hl : π.HasFiniteLength)

theorem single_line : LineChamber {s | ((node W hG δ π).series C).singleLine.χ s ∈
    (single W D hG δ π C d ha hl).integral.Ω} :=
  ofEdge_line hG C (reflection W D hG δ π) d rfl rfl
    (node_admissible W hG δ π ha) (node_length W hG δ π hl)

end Wing
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open BlockOrders

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
  (ψ : SelfDualMeasure X.F (baseExtension X.F) X.ψF)
  {d : ℕ} (τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d)
  (inv : rationalPoints G → InversionFields X.ψF)

local notation "Y" => H.diagram

attribute [local instance] Wing.affine
variable (W : Wing B e) (δ : rationalCharacters W.M)
  (σ : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))
  (E : Wing.Edge W D hG δ σ C) (ha : σ.IsAdmissible) (hl : σ.HasFiniteLength)

local notation "Z₀" => (Wing.node W hG δ σ).series C
local notation "w₁" => Wing.lift W D hG δ σ C
local notation "S₁" => Wing.single W D hG δ σ C E ha hl

/-- Compare the two standard integrals by independent evaluations of
their scalar fractions. The factorization is for the full compact
denominator, including the unnormalized intertwiner. -/
def domainComparison
    (Q : H.diagram.upper.Columns e (Z₀) (w₁))
    (R : Subring F) (hK : ∀ x, x ∈ C.K ↔
      integralEntries R (ρ.rationalMatrix x) ∧ integralEntries R (ρ.rationalMatrix x⁻¹))
    (mass : E.data.mass = H.base.mass)
    (same : ∀ v, Q.left.value v = Q.right.value v)
    (reg : (Z₀).singleLine.RegularMap ((Z₀).singleLine.translate (w₁)) (S₁).op)
    (roots : RootDenominator labels e
      (BlockOrders.bottom (exponent labels e) (wings labels))
      (BlockOrders.bottom (exponent labels e) (-wings labels)) (Y).bottom.rational.den)
    (refined : ∀ s, let z := (Y).P₀.χ (exponents X.b e s)
      z ∈ (Y).bottom.Ω → X.refinedMultiplier ψ τ (inv D.g) s ≠ 0 →
        H.base.num.val z / H.base.den.val z = X.refinedMultiplier ψ τ (inv D.g) s)
    (outer : ∀ s, let y := (Z₀).singleLine.χ s
      y ∈ (S₁).integral.Ω → X.maximalMultiplier ψ τ (inv D.g) s ≠ 0 →
        E.data.num.val y / E.data.den.val y = X.maximalMultiplier ψ τ (inv D.g) s) :
    UpperSeries.Images.Comparison.{u,v,z,v,v} X (Q.images (S₁)) := by
  have h := (H.bottom_line_of_roots roots).common (Wing.single_line W D hG δ σ C E ha hl)
  refine H.wingComparison ψ τ inv W δ σ E ha hl Q R hK mass same reg h.choose ?_
  filter_upwards [h.choose_spec] with s hs
  exact fun hα hβ => ⟨hs.1, refined s hs.1 hβ, hs.2, outer s hs.2 hα⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
