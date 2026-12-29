import Langlands.Global.ClassicalIntegralSubgroup
import Langlands.Automorphic.GroupSchemeQuotientL2
import Langlands.Global.AdelicLocalInclusion
import Langlands.Representation.MatrixCoefficient.ModuloCenter

/-!
# Discrete globalization with separate fixed vectors at each finite place away from `u`

This module states, without proof, Arthur's Lemma 2.3.2 for the split symplectic and odd
orthogonal groups: an irreducible representation `π` of `G(F)`, square integrable modulo the
center, where `G = SplitBC.points b n` and `F` is a `p`-adic field, is the component at a finite
place `u` of an irreducible summand of the discrete spectrum of `G` over a number field `K` with
`K_u ≅ F`, unramified at every other finite place for the integral subgroups
`ClassicalMatrixModel.integralSubgroup`.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, Lemma 2.3.2 (p. 84), proved in §6.2.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy

namespace Langlands.Global.ClassicalMatrixModel

/-- **Globalization of square-integrable representations (Arthur, Lemma 2.3.2), split `B` and
`C` families.** Let `F` be a `p`-adic field, `G = SplitBC.points b n` the split symplectic group
`Sp_{2n}` (`b = .sp`) or odd orthogonal group `SO_{2n+1}` (`b = .oddSO`), and `π` an irreducible
representation of `G(F)` on `V` that is square integrable modulo the center for a Haar measure
`ν` on `G(F)/Z(G(F))`. Then there are a number field `K`, a finite place `u` of `K` and a ring
isomorphism `eu : F ≃ K_u` that is a homeomorphism, such that for every choice of central split
torus data `(T, i, hi, I, e, hc)` of `splitBC K b n` as in the Library's quotient `L²` spaces,
with right action `R` of `G(𝔸_K)` on `L²(G(K) A_G^+ \ G(𝔸_K))` for the canonical quotient
measure, there is a nonzero closed `R`-invariant subspace `P` with no closed invariant subspaces
other than `⊥` and `P`, such that:

1. there is a nonzero linear map `Tu : V → P` with `Tu (π g y) = R (incl_u g) (Tu y)`, where
   `incl_u : G(F) → G(𝔸_K)` is `finitePointsHomeomorph u F eu` followed by the inclusion of the
   `u`-component;
2. for every finite place `v ≠ u` some nonzero `x ∈ P` is fixed by the inclusion of
   `integralSubgroup K b n v` at `v`. -/
def SplitBCDiscreteGlobalizationPerPlaceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ)
    (V : Type w) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (SplitBC.points b n F.Carrier) V)
    [MeasurableSpace
      (SplitBC.points b n F.Carrier ⧸ Subgroup.center (SplitBC.points b n F.Carrier))]
    [BorelSpace
      (SplitBC.points b n F.Carrier ⧸ Subgroup.center (SplitBC.points b n F.Carrier))]
    (ν : Measure
      (SplitBC.points b n F.Carrier ⧸ Subgroup.center (SplitBC.points b n F.Carrier)))
    [ν.IsHaarMeasure],
    π.IsIrreducible → IsSquareIntegrableModCenter π ν →
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (u : FinitePlace K)
      (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (heu : Continuous eu)
      (heu' : Continuous eu.symm),
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ splitBC K b n)
        (hi : Function.Injective (characterRestrict i))
        [(characterRestrict i).range.FiniteIndex]
        (I : Type u) [Fintype I]
        (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
        [(Measure.haar : Measure (normOneSubgroup K (splitBC K b n))).IsMulRightInvariant],
      let νQ := positiveRationalQuotientHaarMeasure K (splitBC K b n) T i
      let R := quotientL2RightAction K (splitBC K b n) T i νQ
        (haarQuotientMeasureRightInvariant K (splitBC K b n) T i hi I e hc)
      ∃ P : Submodule ℂ (QuotientL2 K (splitBC K b n) T i νQ),
        IsClosed (P : Set (QuotientL2 K (splitBC K b n) T i νQ)) ∧ P ≠ ⊥ ∧
        (∀ (a : AdelicGroupPoints K (splitBC K b n)), ∀ x ∈ P, R a x ∈ P) ∧
        (∀ Q : Submodule ℂ (QuotientL2 K (splitBC K b n) T i νQ), Q ≤ P →
          IsClosed (Q : Set (QuotientL2 K (splitBC K b n) T i νQ)) →
          (∀ (a : AdelicGroupPoints K (splitBC K b n)), ∀ x ∈ Q, R a x ∈ Q) →
            Q = ⊥ ∨ Q = P) ∧
        (∃ Tu : V →ₗ[ℂ] P, Tu ≠ 0 ∧ ∀ (g : SplitBC.points b n F.Carrier) (y : V),
          (Tu (π g y) : QuotientL2 K (splitBC K b n) T i νQ) =
            R (ofPlace K (splitBC K b n) (.inr u) (finitePointsHomeomorph u F eu heu heu' g))
              (Tu y)) ∧
        ∀ v : FinitePlace K, v ≠ u → ∃ x ∈ P, x ≠ 0 ∧
          ∀ k ∈ integralSubgroup K b n v, R (ofPlace K (splitBC K b n) (.inr v) k) x = x

end Langlands.Global.ClassicalMatrixModel
