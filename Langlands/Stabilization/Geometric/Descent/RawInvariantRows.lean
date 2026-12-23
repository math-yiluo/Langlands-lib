import Langlands.Stabilization.Geometric.Descent.InvariantRows
import Langlands.Stabilization.Geometric.Descent.RationalPairs
import Langlands.Stabilization.Geometric.Descent.QuotientLevels

/-! # Invariant descent for distinct ordinary unipotent rows -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {i : G.Index} {s : (G.component i).points}
    {B : Type t} {P : D.UnipotentLifts B} (N : NormalizedRows P k)

/-- One row per ordinary local conjugacy class after removal of the central factor. -/
def NormalizedRows.Distinct : Prop :=
  ∀ b m, IsConj (N.lift b).point.val (N.lift m).point.val → b = m

/-- The term of (2.6) after inserting (2.4), with raw unipotent coefficient `a`
and the lift-to-basis ratio `r`. -/
def RationalPair.rawMass (S : Finset (Place F)) (W : CentralTorus G.toMultipleGroup)
    (K : Levels (G.component i).G) (p : RationalPair G i s) (a : ℂ) (r : ℂˣ) : ℂ :=
  (Nat.card (p.unitStabilizer S W K) : ℂ)⁻¹ *
    (invariantWeight (G.component i).reductive S K s *
      (Nat.card (p.stabilizer S) : ℂ)⁻¹ * a) * (r : ℂ)

namespace LocalDescendant

variable (d : LocalDescendant q (q.quotientAt S i s) k)
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))
    {K : Levels (G.component i).G} {p : B → RationalPair G i s}
    {x : ↥(D.ΓunipAt k)} {L : Finset B}

/-- Select simultaneous classes by the equivalence on rational pairs. -/
structure PairRepresentatives (p : B → RationalPair G i s) (K : Levels (G.component i).G)
    (x : ↥(D.ΓunipAt k)) (L : Finset B) : Prop where
  point : ∀ b, (p b).unipotentAt S = d.inclusion (N.lift b).point.val
  mem : ∀ b ∈ L, (N.lift b).label ∈ d.invariantOrbit D x
  unique : ∀ b ∈ L, ∀ m ∈ L, ∀ z ∈ centralUnits S (q.kernel.embed i) K,
    (p b).Equivalent S q.kernel z (p m) → b = m
  covers : ∀ b, (N.lift b).label ∈ d.invariantOrbit D x →
    ∃ m ∈ L, ∃ z ∈ centralUnits S (q.kernel.embed i) K, (p m).Equivalent S q.kernel z (p b)

variable (hc : RationalComponentRatioStatement.{u}) (hL : d.PairRepresentatives N p K x L)

include hc hL in
theorem rows_of_pairs : d.RowRepresentatives N K x L where
  mem := hL.mem
  unique b hb m hm := by
    rintro ⟨z, hz, he⟩
    exact hL.unique b hb m hm z hz ((d.equivalent_iff hc (hL.point b) (hL.point m) z).mpr he)
  covers b hb := by
    obtain ⟨m, hm, z, hz, he⟩ := hL.covers b hb
    exact ⟨m, hm, z, hz, (d.equivalent_iff hc (hL.point m) (hL.point b) z).mp he⟩

variable [Fintype B] {C : CoefficientFamilies.{u,v,w,r} D} {a : B → ℂ}
    (hd : N.Distinct) (R : RowProjection P C a k)

include hd R in
theorem aEll_of_distinct (b : B) : C.aEll (N.lift b).label.val = a b * (P.ratio b : ℂ) := by
  rw [(N.projectsAt_iff C a _).mp (R.all (N.lift b).label), Finset.sum_eq_single b, N.ratio]
  · intro m hm hmb
    exact (hmb (hd m b ((N.lift m).isConj_of_label_eq _ (N.detects b)
      (Finset.mem_filter.mp hm).2))).elim
  · simp

include hc hL hd R in
theorem rawMass_eq (b : B) :
    (p b).rawMass S q.kernel K (a b) (P.ratio b) =
      invariantWeight (G.component i).reductive S K s * d.projectedMass N K C b := by
  rw [RationalPair.rawMass, projectedMass, d.rationalPair_stabilizer hc (hL.point b),
    d.rationalPair_unitStabilizer hc (hL.point b), aEll_of_distinct N hd R]
  ac_rfl

include h hc hL hd R in
theorem rawMass_sum
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) (hK : HyperspecialOutside S K)
    (hs : BoundedOutside S s) (hn : ∀ b, d.Transportable (N.lift b))
    (ht : d.RowTransport N a)
    (hint : ∀ᶠ v in cofinite, localSection (rationalPoints.map (q.map i) s) v ∈
      quotientLevels (q.map i) K v)
    (he : IsElliptic (G.component i).reductive s ↔
      IsElliptic (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s)) :
    (∑ b ∈ L, (p b).rawMass S q.kernel K (a b) (P.ratio b)) =
      invariantWeight (Q.component (q.index i)).reductive S (quotientLevels (q.map i) K)
        (rationalPoints.map (q.map i) s) *
      d.normalizedRationalOrbit (q.index i) (rationalPoints.map (q.map i) s) h C.aEll x := by
  simp_rw [rawMass_eq N d hc hL hd R]
  rw [← Finset.mul_sum, d.projectedMass_sum h N hS hK hs hc hn R ht (rows_of_pairs N d hc hL),
    (q.toCentralExtension.componentQuotient i).invariantWeight_eq hS hK hs hint he]

end LocalDescendant
end Langlands.Stabilization.Geometric.Descent
