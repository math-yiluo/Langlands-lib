import Langlands.Endoscopy.Weighted.PinnedDiagramCases
import Langlands.Endoscopy.Weighted.PinnedBarredDescent
import Langlands.Endoscopy.Weighted.FullMatchingAverage

/-! # Counting the fibres of the product on rational diagram points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

namespace GeometricTarget
open CentralProjection Nonstandard RationalLie

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)

local notation "γ₀" => W.point (P.L.q j.val)
variable (hp : D.HasPinning) (row : W.Row j)

open LeviRealization MatchingFibresCount
local notation "ι₀" => twistRationalMap F D.G
local notation "Δ₀" => C.O.diagramLocus (W.point (P.L.q j.val))

/-- Rational Levi coordinate of a point of the diagram locus. -/
def leviPoint (hp : D.HasPinning) (δ : Δ₀) : P.L.X :=
  Classical.choose ((W.frames hp).model.diagram_preimage j δ.property)

theorem leviPoint_spec (δ : Δ₀) : J.geometric C.O (W.leviPoint j hp δ) = δ.val ∧
    C.O.GeometricPair γ₀ (J.geometric C.O (W.leviPoint j hp δ)) := by
  have h := Classical.choose_spec ((W.frames hp).model.diagram_preimage j δ.property)
  exact ⟨h.1, (W.geometric.mem_matchingLocus j _).mp h.2⟩

theorem rowEquiv_val (δ : Δ₀) :
    (W.rowEquiv j hp row δ).val = P.L.incl (W.leviPoint j hp δ) := by
  change levelPoint (W.frames hp).model δ.val = _
  exact (congrArg (levelPoint (W.frames hp).model) (W.leviPoint_spec j hp δ).1.symm).trans
    (levelPoint_geometric _ _)

include row in
theorem rowEquiv_levi_iff (δ δ' : Δ₀) :
    (space T).IsConjugate (ι₀).range δ.val δ'.val ↔
    P.L.P.IsConjugate ⊤ (W.leviPoint j hp δ) (W.leviPoint j hp δ') := by
  rw [W.rowEquiv_conjugate j hp row, W.rowEquiv_val, W.rowEquiv_val]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨⟨a, ha⟩, Subgroup.mem_top _, P.L.injective ((P.L.conj ⟨a, ha⟩ _).trans he)⟩
  · rintro ⟨a, -, he⟩
    exact ⟨a.val, a.property, (P.L.conj a _).symm.trans (congrArg P.L.incl he)⟩

/-- The component index at the rational Levi point above the given diagram. -/
def diagramIndex (hp : D.HasPinning) (δ : Δ₀) : ℕ :=
  let x := W.leviPoint j hp δ
  (P.L.U.neutral (P.L.P.ad x)).relIndex (P.L.P.centralizer x)

def diagramLabel (hp : D.HasPinning) (row : W.Row j) (δ : Δ₀) : P.Rep j :=
  Classical.choose ((P.sums j).reps.covers _ (W.rowEquiv j hp row δ).property)

theorem diagramLabel_spec (δ : Δ₀) :
    P.R.space.IsConjugate P.M ((P.sums j).δ (W.diagramLabel j hp row δ))
      (P.L.incl (W.leviPoint j hp δ)) := by
  rw [← W.rowEquiv_val j hp row]
  exact Classical.choose_spec ((P.sums j).reps.covers _ (W.rowEquiv j hp row δ).property)

variable {W j}
variable {Q : DiagramJordan D (W.point (P.L.q j.val))}

/-- The matching family over the chosen centralizer and the full set of
pairs before restriction to the surviving twists. -/
structure PositionedDiagram.Matching (hp : D.HasPinning) (Z : W.PositionedDiagram j Q) where
  charts : W.BarredCharts j Z.base
  descent : W.Descent j diagramExistence hp hp.fixedRegularDirection Z.representative
    Z.diagram charts.reference charts.parabolic
  same : descent.base = Z.base
  full : descent.covered.matching.twists.Full

variable (Z : W.PositionedDiagram j Q)

include row in
theorem PositionedDiagram.exists_matching (classes : DiagramMatchingClassesStatement.{a,b,d,e,0,0})
    (hn : D.HasRootNorms) (f : RegularDiagramFibre C.O γ₀) (R : W.BarredCharts j Z.base) :
    ∃ S : Z.Matching hp, S.charts = R := by
  obtain ⟨S, he, ⟨V⟩⟩ := W.descent_at j classes hn hp row f R
  exact ⟨⟨R, S, he, V⟩, rfl⟩

namespace PositionedDiagram.Matching
variable {Z hp} (S : Z.Matching hp)
local notation "V₀" => S.full
local notation "D₀" => S.descent.covered.matching.twists
local notation "R₀" => S.descent.covered.refined
local notation "T₀" => Z.diagram.point.twist

/-- The geometric product itself gives a rational diagram point for every pair. -/
def product (q : (V₀).All) : Δ₀ := by
  refine ⟨(V₀).geometric q, ?_⟩
  rw [← (V₀).geometric_point]
  apply (S.descent.matches_iff _).mp
  apply (W.geometric.mem_matchingLocus j _).mp
  rw [← S.descent.locus]
  exact (V₀).mem q

theorem product_val (q : (V₀).All) : (S.product q).val = (V₀).geometric q := rfl

theorem leviPoint_product (q : (V₀).All) :
    W.leviPoint j hp (S.product q) = (V₀).point q := by
  apply geometric_injective (W.frames hp).model
  exact (W.leviPoint_spec j hp (S.product q)).1.trans ((V₀).geometric_point q).symm

/-- Restrict the full product to surviving twists with ordinary Lie classes. -/
def phi (p : (D₀).Pairs) : Δ₀ := S.product ((V₀).restrictEquiv (R₀) p).val

theorem leviPoint_phi (p : (D₀).Pairs) :
    W.leviPoint j hp (S.phi p) = (S.descent.point p).val :=
  (S.leviPoint_product _).trans ((V₀).point_restrict (R₀) p)

abbrev allFibre (δ : Δ₀) :=
  {q : (V₀).All // (space T).IsConjugate (ι₀).range δ.val (S.product q).val}

abbrev fibre (δ : Δ₀) :=
  {p : (D₀).Pairs // (space T).IsConjugate (ι₀).range δ.val (S.phi p).val}

include row in
theorem covers (δ : Δ₀) : Nonempty (S.allFibre δ) := by
  obtain ⟨q, hq⟩ := (V₀).covers (W.leviPoint j hp δ)
    ((W.rowEquiv_val j hp row δ) ▸ (W.rowEquiv j hp row δ).property)
  refine ⟨q, ?_⟩
  rw [W.rowEquiv_levi_iff j hp row, S.leviPoint_product]
  exact hq

theorem all_count (p : (V₀).All) :
    let y := (D₀).t p.val.1
    let I := (rationalTwistSubgroup ι₀ (T₀).I y).map ι₀
    let N := (rationalTwistSubgroup ι₀ (T₀).N y).map ι₀
    let Z₀ := (space T).centralizer (S.product p).val
    N.relIndex I ≠ 0 ∧ Nat.card (S.allFibre (S.product p)) *
      (Z₀ ⊓ N).relIndex (Z₀ ⊓ (ι₀).range) = N.relIndex I := by
  have e : S.allFibre (S.product p) ≃ {q // (V₀).label q = (V₀).label p} :=
    Equiv.subtypeEquivRight fun q => ((V₀).label_eq_iff_geometric p q).symm.trans eq_comm
  rw [Nat.card_congr e]
  exact (V₀).label_count p

theorem finite_pairs : Finite (D₀).Pairs := by
  let _ := (V₀).finite_all
  exact Finite.of_equiv _ ((V₀).restrictEquiv (R₀)).symm

theorem label_product (q : (V₀).All) :
    W.diagramLabel j hp row (S.product q) = (V₀).label q := by
  have h := W.diagramLabel_spec j hp row (S.product q)
  rw [S.leviPoint_product] at h
  exact (P.sums j).reps.separates _ _ (isConjugate_trans _ h
    (isConjugate_symm _ ((V₀).label_spec q)))

include row in
theorem same_twist {p p' : (D₀).Pairs}
    (h : (space T).IsConjugate (ι₀).range (S.phi p).val (S.phi p').val) : p.1 = p'.1 := by
  rw [W.rowEquiv_levi_iff j hp row, S.leviPoint_phi, S.leviPoint_phi] at h
  exact S.descent.same_twist h

def fibreEquiv (row : W.Row j) (δ : Δ₀) :
    S.fibre δ ≃ S.descent.fibre (W.leviPoint j hp δ) :=
  Equiv.subtypeEquivRight fun p => by
    rw [W.rowEquiv_levi_iff j hp row, S.leviPoint_phi]

/-- A surviving pair above a class guarantees that every pair above the
same class survives. The equivalence keeps the twist and the Lie vector. -/
def allFibreEquiv (row : W.Row j) (δ : Δ₀) (h : Nonempty (S.fibre δ)) :
    S.fibre δ ≃ S.allFibre δ :=
  let e := S.fibreEquiv row δ
  (e.trans ((V₀).fibreEquiv (R₀) _ (h.map e))).trans
    (Equiv.subtypeEquivRight fun q => by
      rw [W.rowEquiv_levi_iff j hp row, S.leviPoint_product])

/-- Count the rational conjugacy fibre and record the support exclusion
when it is empty. -/
theorem multiplicity (δ : Δ₀) :
    let m := W.diagramIndex j hp δ
    let h := Nat.card (DiagramSurvivors (T₀) (D₀).t)
    m ≠ 0 ∧ ((IsEmpty (S.fibre δ) ∧
      ∀ a, P.R.space.conj a (W.rowEquiv j hp row δ).val ∉ P.R.coset) ∨
      (Nonempty (S.fibre δ) ∧ Nat.card (S.fibre δ) * m = h ∧ Nat.card (S.fibre δ) = h / m)) := by
  have e := S.fibreEquiv row δ
  rw [W.rowEquiv_val, Nat.card_congr e]
  obtain ⟨hm, -, hz | hn⟩ := S.descent.multiplicity (W.leviPoint_spec j hp δ).2
  · exact ⟨hm, .inl ⟨⟨fun p => hz.1.false (e p)⟩, hz.2⟩⟩
  exact ⟨hm, .inr ⟨hn.1.map e.symm, hn.2⟩⟩

include row in
theorem at_phi (p : (D₀).Pairs) :
    let m := W.diagramIndex j hp (S.phi p)
    let h := Nat.card (DiagramSurvivors (T₀) (D₀).t)
    m ≠ 0 ∧ Nat.card (S.fibre (S.phi p)) * m = h ∧ Nat.card (S.fibre (S.phi p)) = h / m := by
  rw [Nat.card_congr (S.fibreEquiv row _), diagramIndex, S.leviPoint_phi]
  exact S.descent.at_point p

theorem label_phi (p : (D₀).Pairs) :
    W.diagramLabel j hp row (S.phi p) = (V₀).label ((V₀).restrictEquiv (R₀) p).val :=
  S.label_product row _

include row in
theorem index_phi (p : (D₀).Pairs) :
    W.diagramIndex j hp (S.phi p) = (R₀).componentIndexAt p := by
  have h := (S.descent.matches_iff _).mp (W.leviPoint_spec j hp (S.phi p)).2
  obtain ⟨A₀, hA⟩ := h
  have eq := S.descent.covered.matching.matching.levi_index
    (W.diagramLabel_spec j hp row (S.phi p)) S.descent.model (S.descent.model.converse _ A₀ hA)
  refine eq.trans ?_
  obtain ⟨q, rfl⟩ := (R₀).pairEquiv.surjective p
  have e := (S.label_phi row ((R₀).pairEquiv q)).trans ((V₀).label_restrict (R₀) q)
  exact (congrArg (fun k => ((P.sums j).connected k).relIndex
    (P.R.space.centralizer ((P.sums j).δ k))) e).trans
    (((R₀).componentIndexAt_eq q).trans ((D₀).family.classes.index_eq q)).symm

/-- Formula (2) evaluated at the rational diagram products. -/
theorem average [Fintype (D₀).Pairs] :
    (P.sums j).transferred = (Nat.card (DiagramSurvivors (T₀) (D₀).t) : ℂ)⁻¹ *
      ∑ p : (D₀).Pairs, (W.diagramIndex j hp (S.phi p) : ℂ) *
        P.transferTerm j (W.diagramLabel j hp row (S.phi p)) := by
  refine ((V₀).average_pairs (R₀)).trans (congrArg (_ * ·) (Finset.sum_congr rfl ?_))
  intro p _
  exact congrArg₂ (· * ·) (congrArg (Nat.cast : ℕ → ℂ) (S.index_phi row p).symm)
    (congrArg (P.transferTerm j) (S.label_phi row p).symm)

end PositionedDiagram.Matching
end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
