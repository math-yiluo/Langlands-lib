import Langlands.BaseChange.CyclicJacquetBalancedBlocks
import Langlands.BaseChange.CyclicJacquetTableFixed
import Langlands.BaseChange.CyclicSteinbergJacquetModel
import Langlands.Representation.Filtration.MultiplicityStatement
import Langlands.Representation.Filtration.SimpleSubquotientFactorProof

/-! # Twist-fixed constituents of a cyclic Steinberg Jacquet module -/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization
open PadicField.TopologicalData Unramified

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ) (C : BlockShape (m + 1))

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "J" => (T).normalizedJacquet C
  (CyclicSteinbergColumnTrace.inducedSteinberg.{u, v} F h ζ)

set_option hygiene false in
local notation "δ" => (((unramifiedSmoothCharacter T ζ).toMonoidHom.comp determinant).comp
  (C.leviEmbedding F.Carrier))

/-- Every twist-fixed irreducible smooth subquotient of the Jacquet module
has multiplicity one and is equivalent to the product from the equal-row table. -/
def CyclicJacquetTwistConstituentsStatement : Prop :=
  IsPrimitiveRoot ζ r → ‖(ζ : ℂ)‖ = 1 →
  ∀ (hJ : IsSmooth (J)) (D : SmoothRep.{0, u, max u v} ℂ (C.Levi F.Carrier)),
    D.IsIrreducible → SmoothRep.IsSubquotient D (SmoothRep.of (J) hJ) →
    Nonempty (D.representation.Equiv (twist δ D.representation)) →
    HasJordanHolderMultiplicity (Rep.of (J)) D.obj 1 ∧
      ∃ (hdiv : ∀ i, r ∣ C.size i) (hr : 0 < r),
        Nonempty (D.representation.Equiv
          (FiniteTensor.external (balancedTargetBlock.{u, v} hdiv F (d + 1) hr ζ)))

set_option allowUnsafeReducibility true in
attribute [local irreducible] CyclicSteinbergColumnTrace.inducedSteinberg

set_option maxHeartbeats 6000000 in
theorem cyclicJacquetTwistConstituents :
    CyclicJacquetTwistConstituentsStatement.{u, v} F h ζ C := by
  intro hprim hz hJ D hD hsub hfix
  obtain ⟨k, e, s, hgrade⟩ := cyclicSteinbergJacquetModel.{u, v} p F h ζ C
  have htable := fun w : MinimalRepresentatives (rowShape h) C =>
    cyclicJacquetTableFixed.{u, v} F h ζ w hprim hz
  have hs : s.HasSimpleFactors := fun i =>
    (Weil.IsomorphismInvariance.irreducible_iff (hgrade i).some).mpr (htable (e i)).2.1
  obtain ⟨S, U, ⟨iSU⟩⟩ := hsub
  obtain ⟨j, ⟨f⟩⟩ := simpleSubquotientFactor ℂ (C.Levi F.Carrier)
    (SmoothRep.of (J) hJ) k s hs D S U hD ⟨SmoothRep.equivOfIso iSU⟩
  have hbalanced (i : Fin k) (q : (s.gradedRepresentation i).ρ.Equiv D.representation) :
      ∃ hdiv : ∀ l, r ∣ C.size l,
        tablesEquiv (rowShape h) C (e i) = cyclicJacquetBalancedTable h C hdiv := by
    let b := (hgrade i).some.symm.trans q
    exact (htable (e i)).2.2
      ⟨b.trans (hfix.some.trans (twistEquiv δ b.symm))⟩
  obtain ⟨hdiv, hj⟩ := hbalanced j f.symm
  have hindex (i : Fin k) (q : (s.gradedRepresentation i).ρ.Equiv D.representation) :
      i = j := by
    obtain ⟨hdiv', hi⟩ := hbalanced i q
    exact e.injective ((tablesEquiv (rowShape h) C).injective (hi.trans hj.symm))
  have hr : 0 < r := Nat.pos_of_ne_zero (fun he => by simp [he] at h)
  refine ⟨⟨k, s, hs, ?_⟩, hdiv, hr, ?_⟩
  · change Nat.card {i : Fin k // Nonempty ((s.gradedRepresentation i).ρ.Equiv D.representation)}
      = 1
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨j, ⟨f.symm⟩⟩, ?_⟩
    rintro ⟨i, ⟨q⟩⟩
    exact Subtype.ext (hindex i q)
  · obtain ⟨b⟩ := cyclicJacquetBalancedBlocks.{u, v} F h ζ hdiv (w := e j) hj hr
    exact ⟨f.trans ((hgrade j).some.trans b)⟩

end Langlands.BaseChange.CyclicJacquetTableRefinement
