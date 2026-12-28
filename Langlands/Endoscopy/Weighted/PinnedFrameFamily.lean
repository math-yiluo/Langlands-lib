import Langlands.Endoscopy.Weighted.DiagramFrameRow
import Langlands.Endoscopy.Weighted.PinnedMatchingDescent

/-! # Matching families at arbitrary rational points of a compact pinned row -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget
open Langlands.Geometry.Building TwistedConjugacy MatchingFibresCount
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular) (hp : D.HasPinning)
  (row : W.Row j) (hn : D.HasRootNorms)
local notation "γ₀" => W.point (P.L.q j.val)
local notation "Δ₀" => C.O.diagramLocus (W.point (P.L.q j.val))
local notation "ι₀" => twistRationalMap F D.G

/-- A compact family based at the specified rational point and its frame. -/
structure CompactFamily (I : DiagramJordan D γ₀) (x : Δ₀) (Q : DiagramFrame D) where
  joins : Q.Joins C.O γ₀ x.val
  log : Q.Logarithm I
  parameter : log.Parameter C.O x.val
  pairs : parameter.Family
  realization : pairs.Row (W.frames hp).model j

include row hn in
theorem family_at (I : DiagramJordan D γ₀) (x : Δ₀) (Q : DiagramFrame D)
    (h : Q.Joins C.O γ₀ x.val) : Nonempty (W.CompactFamily j hp I x Q) := by
  have decomp := pinnedDecomposition T _ (corootCorrection T J.coroot) L
  have := decomp.topological
  have := decomp.separated
  obtain ⟨hG, hH⟩ := D.bounds_of_norms T hn
  obtain ⟨f⟩ := W.regular_of_match j row ⟨_, (W.rowEquiv j hp row x).property⟩
  obtain ⟨l⟩ := Q.exists_logarithm I hH h
  obtain ⟨p⟩ := l.exists_parameter hG hp f h
  obtain ⟨v⟩ := p.exists_family
  have hm := W.model j row diagramRemoval diagramExistence hp hp.fixedRegularDirection f
  obtain ⟨r⟩ := v.exists_row (W.frames hp).model j hG (J.position L).1 hm
  exact ⟨⟨h, l, p, v, r⟩⟩

include hp row hn in
/-- The three alternatives before imposing a position on the torsion class. -/
theorem frame_cases :
    (¬ IsCompactElement γ₀ ∧ (∀ x : Δ₀, ∀ g,
      P.R.space.conj g (W.rowEquiv j hp row x).val ∉ P.R.coset) ∧
      (∀ k, (P.sums j).integral k = 0) ∧ (P.sums j).transferred = 0) ∨
    (Δ₀ = ∅ ∧ W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧
      IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0) ∨
    ∃ I : DiagramJordan D γ₀, (Δ₀).Nonempty ∧ (C.O.diagramLocus I.ε).Nonempty ∧
      ∀ x : Δ₀, ∀ Q : DiagramFrame D, Q.Joins C.O γ₀ x.val →
        Nonempty (W.CompactFamily j hp I x Q) := by
  by_cases hc : IsCompactElement γ₀
  · right
    by_cases he : Δ₀ = ∅
    · exact .inl ⟨he, W.empty_matching j hp row he⟩
    have hx := Set.nonempty_iff_ne_empty.mpr he
    obtain ⟨x, Q, hQ⟩ := hx
    obtain ⟨f⟩ := W.regular_of_match j row ⟨_, (W.rowEquiv j hp row ⟨x, Q, hQ⟩).property⟩
    obtain ⟨I⟩ := (diagramJordan _ _ hQ.1 hc f.endoscopic).1
    obtain ⟨K⟩ := W.family_at j hp row hn I ⟨x, Q, hQ⟩ Q hQ
    exact .inr ⟨I, ⟨x, Q, hQ⟩, ⟨_, Q, K.log.joins hQ⟩, W.family_at j hp row hn I⟩
  exact .inl ⟨hc, W.noncompact_diagram j hp row hc⟩

namespace CompactFamily
variable {W j hp} {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  (K : W.CompactFamily j hp I x Q)
local notation "V₀" => K.pairs
local notation "U₀" => K.realization

/-- A product as an actual point of the original matching locus. -/
def product (p : (V₀).Pairs) : Δ₀ := ⟨(V₀).phi p, (V₀).descent.2.2.2.1 p⟩

theorem product_row (p : (V₀).Pairs) : (W.rowEquiv j hp row (K.product p)).val =
    (U₀).levi.point ((V₀).phi p) := by
  rw [W.rowEquiv_val]
  exact ((U₀).chart.point _).symm.trans
    (congrArg (U₀).levi.point (W.leviPoint_spec j hp (K.product p)).1)

theorem product_label (p : (V₀).Pairs) : W.diagramLabel j hp row (K.product p) = (U₀).label p := by
  have h := W.diagramLabel_spec j hp row (K.product p)
  rw [← W.rowEquiv_val j hp row, K.product_row row] at h
  exact (P.sums j).reps.separates _ _ (isConjugate_trans _ h (isConjugate_symm _ ((U₀).label_spec p)))

theorem covers (y : Δ₀) : ∃ p, (space T).IsConjugate (ι₀).range y.val (K.product p).val :=
  (V₀).descent.2.2.2.2 y.val y.property

include hn in
theorem finite_pairs : Finite (V₀).Pairs := (U₀).finite_pairs (D.bounds_of_norms T hn).1

theorem support (p : (V₀).Pairs) (g : P.R.G)
    (hit : P.R.space.conj g (W.rowEquiv j hp row (K.product p)).val ∈ P.R.coset) :
    (V₀).survives p.val.1 := by
  rw [K.product_row row] at hit
  exact (U₀).support p g hit

include row in
theorem support_of_conjugate (y : Δ₀) (p : (V₀).Pairs)
    (h : (space T).IsConjugate (ι₀).range y.val (K.product p).val)
    (hit : ∃ g, P.R.space.conj g (W.rowEquiv j hp row y).val ∈ P.R.coset) :
    (V₀).survives p.val.1 := by
  obtain ⟨g, hg⟩ := hit
  obtain ⟨a, -, ha⟩ := (W.rowEquiv_conjugate j hp row _ _).mp h
  apply K.support row p (a⁻¹ * g)
  rw [← ha, P.R.space.conj_mul, HyperspecialMatching.conj_inv_conj]
  exact hg

theorem zero_of_no_survivor (h : IsEmpty {i // (V₀).survives i}) :
    (∀ k, (P.sums j).integral k = 0) ∧ (P.sums j).transferred = 0 := by
  have hz (k : P.Rep j) : (P.sums j).integral k = 0 := by
    have hm := (U₀).exclude h _ ((P.sums j).reps.mem k)
    rw [← (P.comparison unitSpan movingOrder).integral j k]
    exact LinearMap.mem_ker.mp (offUnitSpan_le_ker.{a,b,0,e,0} F P.R P.top
      (Submodule.subset_span ⟨_, _, _, P.integrals j k, hm⟩))
  refine ⟨hz, Finset.sum_eq_zero fun k _ => ?_⟩
  rw [hz, mul_zero, zero_div]

end CompactFamily
end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
