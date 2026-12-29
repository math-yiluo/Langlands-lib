import Langlands.Global.ClassicalIntegralSubgroup
import Langlands.Automorphic.GroupSchemeQuotientL2
import Langlands.Global.AdelicLocalInclusion
import Langlands.Representation.MatrixCoefficient.ModuloCenter

/-!
# Globalization of square-integrable representations of split `Sp_{2n}` and `SO_{2n+1}`

This module states, without proof, Arthur's Lemma 2.3.2 for the split symplectic and odd
orthogonal groups: an irreducible representation `π` of `G(F)`, square integrable modulo the
center, where `G = SplitBC.points b n` and `F` is a `p`-adic field, is the component at a finite
place `u` of an irreducible summand of the discrete spectrum of `G` over a number field `K` with
`K_u ≅ F`, unramified at every other finite place for the integral subgroups
`ClassicalMatrixModel.integralSubgroup`. The predicate `IsDiscreteGlobalization` names the
global datum: the summand `P` and an equivariant embedding of `π` into it whose image is fixed by
the integral subgroups at all finite places other than `u`.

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

/-- **Discrete globalization datum.** For a number field `K`, the split group
`Ġ = splitBC K b n`, central split torus data `(T, i, hi, I, e, hc)` of `Ġ` (with right-invariant
Haar measure on `normOneSubgroup K Ġ`), a finite place `u` of `K`, a `p`-adic field `F` with a
ring isomorphism `eu : F ≃ K_u` that is a homeomorphism, and a representation `π` of
`G(F) = SplitBC.points b n F` on `V`: a submodule `P` of `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` (for the
canonical quotient measure, with right action `R`) together with a linear map `Tu : V → P` is a
*discrete globalization of `π` at `u`* when

1. `P` is closed, nonzero and `R`-invariant, and every closed `R`-invariant `Q ≤ P` is `⊥` or `P`;
2. `Tu` is nonzero and `Tu (π g y) = R (incl_u g) (Tu y)`, where `incl_u : G(F) → Ġ(𝔸_K)` is
   `finitePointsHomeomorph u F eu` followed by the inclusion of the `u`-component;
3. every vector `Tu y` is fixed by the inclusion at `v` of `integralSubgroup K b n v`, for every
   finite place `v ≠ u`. -/
def IsDiscreteGlobalization (K : Type u) [Field K] [NumberField K] (b : SplitBC.Family) (n : ℕ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ splitBC K b n)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (splitBC K b n))).IsMulRightInvariant]
    (u : FinitePlace K) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (heu : Continuous eu)
    (heu' : Continuous eu.symm)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (SplitBC.points b n F.Carrier) V)
    (P : Submodule ℂ (QuotientL2 K (splitBC K b n) T i
      (positiveRationalQuotientHaarMeasure K (splitBC K b n) T i)))
    (Tu : V →ₗ[ℂ] P) : Prop :=
  let νQ := positiveRationalQuotientHaarMeasure K (splitBC K b n) T i
  let R := quotientL2RightAction K (splitBC K b n) T i νQ
    (haarQuotientMeasureRightInvariant K (splitBC K b n) T i hi I e hc)
  IsClosed (P : Set (QuotientL2 K (splitBC K b n) T i νQ)) ∧ P ≠ ⊥ ∧
    (∀ (a : AdelicGroupPoints K (splitBC K b n)), ∀ x ∈ P, R a x ∈ P) ∧
    (∀ Q : Submodule ℂ (QuotientL2 K (splitBC K b n) T i νQ), Q ≤ P →
      IsClosed (Q : Set (QuotientL2 K (splitBC K b n) T i νQ)) →
      (∀ (a : AdelicGroupPoints K (splitBC K b n)), ∀ x ∈ Q, R a x ∈ Q) →
        Q = ⊥ ∨ Q = P) ∧
    Tu ≠ 0 ∧
    (∀ (g : SplitBC.points b n F.Carrier) (y : V),
      (Tu (π g y) : QuotientL2 K (splitBC K b n) T i νQ) =
        R (ofPlace K (splitBC K b n) (.inr u) (finitePointsHomeomorph u F eu heu heu' g))
          (Tu y)) ∧
    ∀ (y : V) (v : FinitePlace K), v ≠ u → ∀ k ∈ integralSubgroup K b n v,
      R (ofPlace K (splitBC K b n) (.inr v) k) (Tu y) = Tu y

/-- **Globalization of square-integrable representations (Arthur, Lemma 2.3.2), split `B` and
`C` families.** Let `F` be a `p`-adic field, `G = SplitBC.points b n` the split symplectic group
`Sp_{2n}` (`b = .sp`) or odd orthogonal group `SO_{2n+1}` (`b = .oddSO`), and `π` an irreducible
representation of `G(F)` on `V` that is square integrable modulo the center for a Haar measure
`ν` on `G(F)/Z(G(F))`. Then there are a number field `K`, a finite place `u` of `K` and a ring
isomorphism `eu : F ≃ K_u` that is a homeomorphism, such that for every choice of central split
torus data `(T, i, hi, I, e, hc)` of `splitBC K b n` as in the Library's quotient `L²` spaces,
there are a submodule `P` of `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` and a linear map `Tu : V → P` forming a
discrete globalization of `π` at `u` (`IsDiscreteGlobalization`): `P` is an irreducible closed
invariant subspace, `Tu` is nonzero and `G(F)`-equivariant through `G(F) ≃ Ġ(K_u)`, and the image
of `Tu` is fixed by `integralSubgroup K b n v` at every finite place `v ≠ u`. -/
def SplitBCDiscreteGlobalizationStatement : Prop :=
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
      ∃ (P : Submodule ℂ (QuotientL2 K (splitBC K b n) T i
          (positiveRationalQuotientHaarMeasure K (splitBC K b n) T i)))
        (Tu : V →ₗ[ℂ] P),
        IsDiscreteGlobalization K b n T i hi I e hc u F eu heu heu' π P Tu

end Langlands.Global.ClassicalMatrixModel
