import Langlands.Endoscopy.CoTempered.FlagInducing

/-! # The six intertwining integrals from a single Levi model -/

noncomputable section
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

namespace FlagTorus
open FlagSeries
attribute [local instance] FlagSeries.monoSplit FlagSeries.monoFactor

section Chart
variable {H : Type u} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  [LocallyCompactSpace H] {K : OpenSubgroup H}
  {X Y : Series.{u,v,0} (Parameters b k) K} {T : Y.NormChart} (h : T = Y.normChart)

private theorem target_scalar (I : X.IntegralData (Y.withChart T))
    (p : Parameters b k) (hp : X.χ p ∈ (I.targetChart h).Ω) :
    ∃ h' : X.χ p ∈ I.Ω, (I.targetChart h).scalar ⟨_, hp⟩ = I.scalar ⟨_, h'⟩ := by
  subst T
  exact ⟨hp, rfl⟩

private theorem source_scalar (I : (Y.withChart T).IntegralData X)
    (p : Parameters b k) (hp : Y.χ p ∈ (I.sourceChart h).Ω) :
    ∃ h' : T.χ p ∈ I.Ω, (I.sourceChart h).scalar ⟨_, hp⟩ = I.scalar ⟨_, h'⟩ := by
  subst T
  exact ⟨hp, rfl⟩
end Chart

/-- Algebraic inputs common to all three orders. -/
structure Frame (B : FlagTorus a j labels ρ) where
  δ : Index b k → rationalCharacters M
  m : Index b k → ℤ
  nonzero : ∀ i, m i ≠ 0
  degree : ∀ i : Fin b.val, m (.inl i.rev) = m (.inl i)
  powers : ∀ d i, latticePairing A (rationalCharacters.equivCharacterLattice A
    (characterRestrict a (δ d))) (B.axis i) = if i = d then m i else 0
  g : rationalPoints G
  i : M ≅ M
  hi : i.hom ≫ j = j ≫ (G.innerIso g).hom
  θ : A ⟶ A
  torus : CommGroupScheme.groupHom θ ≫ a = a ≫ i.hom
  action : ∀ d, B.axis d ≫ θ = axes B.axis d

namespace Frame
variable {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  (D : Frame B) (hG : IsConnectedReductive G) (π : SmoothRep.{0,u,v} ℂ (rationalPoints M))
  (C : FlagCompact G) (R : FlagRanks labels s) (S : FlagRanks labels t)

def node : FlagSeries.{u,v} G b k := B.inducing hG R D.δ π

def reflect : (D.node hG π R).Reflection := B.reflection hG R D.δ π D.g D.i D.hi

def other : FlagSeries.{u,v} G b k := (D.reflect hG π R).target C

local notation "X₀" => D.node hG π R
local notation "Y₀" => D.node hG π S
local notation "wX" => D.other hG π C R
local notation "wY" => D.other hG π C S
local notation "r₀" => D.reflect hG π R

/-- A maximal split basis is needed only at the three unreflected flags. -/
structure BasisAt (D : Frame B) (hG : IsConnectedReductive G)
    (π : SmoothRep.{0,u,v} ℂ (rationalPoints M)) (R : FlagRanks labels s) where
  I : Type w
  [finite : Fintype I]
  basis : BlockBasis (D.node hG π R).r.data.i (D.node hG π R).r.data.f (matrixWeight B.f)
    (fun i => Coordinate.dilation B.axis (labels i))
    (fun i => (Coordinate.degree D.m (labels i) : ℝ)) I

variable {D hG π R S}
  (U : D.BasisAt.{u,v,w} hG π R) (V : D.BasisAt.{u,v,w} hG π S)

def coordinates : Coordinates.{u,v,w} (X₀) labels s ρ where
  torus := B.onModel hG R
  ranks := R
  realizes := B.realizes hG R
  m := D.m
  nonzero := D.nonzero
  powers := D.powers
  I := U.I
  finite := U.finite
  basis := U.basis

def reverses (U : D.BasisAt.{u,v,w} hG π R) : (coordinates U).Reverses (r₀) :=
  ⟨D.θ, D.torus, D.action, D.degree⟩

local notation "l₀" => B.vertical hG R S D.δ π C
local notation "r₁" => B.translatedVertical hG R S D.δ π C D.g D.i D.hi

def left (U : D.BasisAt.{u,v,w} hG π R) (V : D.BasisAt.{u,v,w} hG π S)
    (c : Scale (X₀) C) : OrderedEdge hG labels (l₀) s t :=
  (coordinates U).edge hG (l₀) S ((coordinates U).matches_of_axes (l₀) (coordinates V)
    (𝟙 A) (by change (𝟙 A.toGrp) ≫ a = a ≫ 𝟙 M; simp)
    (fun i => Category.comp_id (B.axis i))) c

def right (U : D.BasisAt.{u,v,w} hG π R) (V : D.BasisAt.{u,v,w} hG π S)
    (c : Scale (wX) C) : OrderedEdge hG (relabel labels) (r₁) s t :=
  ((reverses U).coordinates C).edge hG (r₁) S.relabeled
    ((reverses U).matches_vertical C (reverses V) (r₁)
      (𝟙 A) (by change (𝟙 A.toGrp) ≫ a = a ≫ 𝟙 M; simp)
      (fun i => Category.comp_id (B.axis i))) c

def across (P : FlagRanks.Pair labels s t) (U : D.BasisAt.{u,v,w} hG π P.source)
    (c : Scale (D.node hG π P.source) C) :
    OrderedEdge hG labels ((D.reflect hG π P.source).move C) s t :=
  (coordinates U).edge hG _ P.target ((reverses U).matches_reversal C P.target P.transport) c

section Assembly
variable (D hG π) (e : Fin k → ℝ) (pos : ∀ d, 0 < e d) (inj : Function.Injective e)
local notation "Q₂" => FlagRanks.Pair.sorted labels e pos inj
local notation "Q₁" => FlagRanks.Pair.middle labels e pos inj
local notation "Q₀" => FlagRanks.Pair.bottom labels e pos inj
local notation "L₂" => D.node hG π (Q₂).source
local notation "L₁" => D.node hG π (Q₁).source
local notation "L₀" => D.node hG π (Q₀).source
local notation "R₂" => D.other hG π C (Q₂).source
local notation "R₁" => D.other hG π C (Q₁).source
local notation "R₀" => D.other hG π C (Q₀).source
local notation "W₂" => D.reflect hG π (Q₂).source

/-- The remaining inputs for the six standard integrals, with each
normalization specified on the character chart of its source. -/
structure Rectangle where
  sorted : D.BasisAt.{u,v,w} hG π (Q₂).source
  middle : D.BasisAt.{u,v,w} hG π (Q₁).source
  bottom : D.BasisAt.{u,v,w} hG π (Q₀).source
  reorder : Scale (L₂) C
  long : Scale (L₁) C
  base : Scale (L₀) C
  top : Scale (L₂) C
  reorder' : Scale (R₂) C
  long' : Scale (R₁) C
  admissible : π.IsAdmissible
  length : π.HasFiniteLength

namespace Rectangle
variable {D hG π C e pos inj} (H : Rectangle.{u,v,w} D hG π C e pos inj)

local notation "x₀" => exponent labels e
local notation "a₀" => wings labels

private theorem right_step :
    DiagramStep (relabel labels) e (BlockOrders.sorted x₀ a₀) (BlockOrders.middle x₀ a₀) := by
  left
  have h := RegularStep.right (x := exponent (relabel labels) e) (a := wings (relabel labels))
  simpa only [exponent_eq, wings_eq, neg_neg] using h

private theorem long_step :
    DiagramStep (relabel labels) e (BlockOrders.middle x₀ a₀) (BlockOrders.bottom x₀ a₀) := by
  left
  have h := RegularStep.translated (x := exponent (relabel labels) e) (a := wings (relabel labels))
  simpa only [exponent_eq, wings_eq, neg_neg] using h

/-- All six continued standard integrals for one rational Levi model.
The point parabolics, their changes, the two columns of character charts
and the required convergence directions are constructed here. -/
def diagram : IntegralDiagram.{u,v} b k C.K := by
  have a₂ := B.admissible hG (Q₂).source D.δ π H.admissible
  have l₂ := B.finiteLength hG (Q₂).source D.δ π H.length
  have a₁ := B.admissible hG (Q₁).source D.δ π H.admissible
  have l₁ := B.finiteLength hG (Q₁).source D.δ π H.length
  have a₀' := B.admissible hG (Q₀).source D.δ π H.admissible
  have l₀' := B.finiteLength hG (Q₀).source D.δ π H.length
  let r := (D.reflect hG π (Q₁).source).move C
  exact IntegralDiagram.ofChart (P₂ := (L₂).series C)
    (w₂ := (L₂).lift (L₂) C D.g D.i (W₂).hi) (T := (W₂).chart C)
    (P₁ := (L₁).series C) (P₀ := (L₀).series C) (wP₁ := (R₁).series C) (wP₀ := (R₀).series C)
    ((W₂).chart_eq C)
    ((Frame.left C H.sorted H.middle H.reorder).integral e (.inl .left) a₂ l₂)
    ((Frame.left C H.middle H.bottom H.long).integral e (.inl .long) a₁ l₁)
    ((across C (Q₀) H.bottom H.base).integral e (.inr ⟨rfl,rfl⟩) a₀' l₀')
    ((across C (Q₂) H.sorted H.top).integral e (.inl .top) a₂ l₂) rfl (fun _ _ => rfl)
    ((Frame.right C H.sorted H.middle H.reorder').integral e right_step
      (((W₂).move C).admissible a₂) (((W₂).move C).finiteLength l₂))
    ((Frame.right C H.middle H.bottom H.long').integral e long_step
      (r.admissible a₁) (r.finiteLength l₁)) a₂

theorem top_rep : H.diagram.sorted.change.w.rep = D.g := by
  rw [H.diagram.top]
  rfl

theorem right_rep : H.diagram.reorder'.change.w.rep = 1 := by
  have h := Series.IntegralData.sourceChart_lift ((W₂).chart_eq C)
    ((Frame.right C H.sorted H.middle H.reorder').integral e right_step
      (((W₂).move C).admissible (B.admissible hG (Q₂).source D.δ π H.admissible))
      (((W₂).move C).finiteLength (B.finiteLength hG (Q₂).source D.δ π H.length)))
  exact congrArg (fun w => w.rep) h

theorem product :
    H.diagram.bottom.change.w.rep * (H.diagram.long.change.w.rep * H.diagram.reorder.change.w.rep) =
    H.diagram.long'.change.w.rep * (H.diagram.reorder'.change.w.rep * H.diagram.sorted.change.w.rep) := by
  rw [H.right_rep, H.top_rep]
  change D.g * (1 * 1) = 1 * (1 * D.g)
  simp

theorem right_apply (x : Parameters b k) (v : π) :
    H.diagram.reorder'.change.identify x v = v :=
  Series.IntegralData.sourceChart_apply ((W₂).chart_eq C)
    ((Frame.right C H.sorted H.middle H.reorder').integral e right_step
      (((W₂).move C).admissible (B.admissible hG (Q₂).source D.δ π H.admissible))
      (((W₂).move C).finiteLength (B.finiteLength hG (Q₂).source D.δ π H.length))) x v

theorem coefficients (x : Parameters b k) (v : π) :
    H.diagram.bottom.change.identify x (H.diagram.long.change.identify x
      (H.diagram.reorder.change.identify x v)) =
    H.diagram.long'.change.identify x (H.diagram.reorder'.change.identify x
      (H.diagram.sorted.change.identify x v)) := by
  rw [H.diagram.topId, H.right_apply]
  rfl

theorem bottom_scalar (z : H.diagram.bottom.Ω) :
    H.diagram.bottom.scalar z = H.base.num.val z.val / H.base.den.val z.val := rfl

theorem left_scalar (z : H.diagram.reorder.Ω) :
    H.diagram.reorder.scalar z = H.reorder.num.val z.val / H.reorder.den.val z.val := rfl

theorem long_scalar (z : H.diagram.long.Ω) :
    H.diagram.long.scalar z = H.long.num.val z.val / H.long.den.val z.val := rfl

theorem translated_scalar (z : H.diagram.long'.Ω) :
    H.diagram.long'.scalar z = H.long'.num.val z.val / H.long'.den.val z.val := rfl

theorem top_scalar (x : Parameters b k) (hx : H.diagram.P₂.χ x ∈ H.diagram.sorted.Ω) :
    H.diagram.sorted.scalar ⟨_, hx⟩ =
      H.top.num.val (((L₂).series C).χ x) / H.top.den.val (((L₂).series C).χ x) := by
  obtain ⟨_, eq⟩ := target_scalar ((W₂).chart_eq C)
    ((across C (Q₂) H.sorted H.top).integral e (.inl .top)
      (B.admissible hG (Q₂).source D.δ π H.admissible)
      (B.finiteLength hG (Q₂).source D.δ π H.length)) x hx
  exact eq

theorem right_scalar (x : Parameters b k)
    (hx : (H.diagram.P₂.translate H.diagram.w₂).χ x ∈ H.diagram.reorder'.Ω) :
    H.diagram.reorder'.scalar ⟨_, hx⟩ =
      H.reorder'.num.val (((R₂).series C).χ x) / H.reorder'.den.val (((R₂).series C).χ x) := by
  obtain ⟨_, eq⟩ := source_scalar ((W₂).chart_eq C)
    ((Frame.right C H.sorted H.middle H.reorder').integral e right_step
      (((W₂).move C).admissible (B.admissible hG (Q₂).source D.δ π H.admissible))
      (((W₂).move C).finiteLength (B.finiteLength hG (Q₂).source D.δ π H.length))) x hx
  exact eq

end Rectangle
end Assembly

end Frame
end FlagTorus
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
