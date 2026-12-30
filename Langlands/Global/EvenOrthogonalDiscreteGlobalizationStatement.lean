import Langlands.Global.EvenOrthogonalSpecialCompact
import Langlands.Global.EvenOrthogonalSameLeviIntertwining
import Langlands.Automorphic.GroupSchemeQuotientL2
import Langlands.Global.AdelicLocalInclusion
import Langlands.Representation.MatrixCoefficient.ModuloCenter

/-!
# Globalization of square-integrable representations of quasi-split `SO_{2m+2}`

This module states, without proof, Arthur's Lemma 2.3.2 for the quasi-split even special
orthogonal groups in the simple elliptic range (excluding split `SO₂`).
An irreducible representation `π` of `G(F) = EvenOrthogonal.MatrixModel.points
m d_u`, square integrable modulo the center, where `F` is a `p`-adic field, is the component at a
finite place `u` of an irreducible summand of the discrete spectrum of `evenSO K m d` over a
number field `K` with `K_u ≅ F` and `d = d_u a²` in `K_u`. At every other finite place `v` the
summand has vectors fixed by a special maximal compact subgroup `K_v` adapted to
the standard torus and the standard minimal parabolic, and `K_v` is the
integral subgroup at all but finitely many `v`. The predicate `IsDiscreteGlobalization` names the
global datum.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, Lemma 2.3.2 (p. 84), proved in §6.2.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy

namespace Langlands.Global.EvenOrthogonalGroupScheme

attribute [local instance] SplitBC.padic_charZero

/-- **Discrete globalization datum, quasi-split `SO_{2m+2}`.** For a number field `K`, the group
`Ġ = evenSO K m d`, central split torus data `(T, i, hi, I, e, hc)` of `Ġ` (with right-invariant
Haar measure on `normOneSubgroup K Ġ`), a finite place `u` of `K`, a `p`-adic field `F` with a
ring isomorphism `eu : F ≃ K_u` that is a homeomorphism, units `d_u, a` of `F` with
`eu (d_u a²) = d`, subgroups `Kf v` of `Ġ(K_v)` at the finite places, and a representation `π` of
`G(F) = EvenOrthogonal.MatrixModel.points m d_u` on `V`: a submodule `P` of
`L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` (for the canonical quotient measure, with right action `R`) together
with a linear map `Tu : V → P` is a *discrete globalization of `π` at `u`* when

1. `P` is closed, nonzero and `R`-invariant, and every closed `R`-invariant `Q ≤ P` is `⊥` or `P`;
2. `Tu` is nonzero and `Tu (π g y) = R (incl_u g) (Tu y)`, where `incl_u : G(F) → Ġ(𝔸_K)` is
   `scaledPointsHomeomorph (.inr u) eu heu heu' du a hd` followed by the inclusion of the
   `u`-component;
3. every vector `Tu y` is fixed by the inclusion at `v` of `Kf v`, for every finite place
   `v ≠ u`. -/
def IsDiscreteGlobalization (K : Type u) [Field K] [NumberField K] (m : ℕ) (d : Kˣ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ evenSO K m d)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (evenSO K m d))).IsMulRightInvariant]
    (u : FinitePlace K) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (heu : Continuous eu)
    (heu' : Continuous eu.symm) (du a : F.Carrierˣ)
    (hd : eu ↑(du * a ^ 2) = algebraMap K (placeCompletion K (.inr u)) d)
    (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (evenSO K m d) (.inr v)))
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (EvenOrthogonal.MatrixModel.points m du) V)
    (P : Submodule ℂ (QuotientL2 K (evenSO K m d) T i
      (positiveRationalQuotientHaarMeasure K (evenSO K m d) T i)))
    (Tu : V →ₗ[ℂ] P) : Prop :=
  let νQ := positiveRationalQuotientHaarMeasure K (evenSO K m d) T i
  let R := quotientL2RightAction K (evenSO K m d) T i νQ
    (haarQuotientMeasureRightInvariant K (evenSO K m d) T i hi I e hc)
  IsClosed (P : Set (QuotientL2 K (evenSO K m d) T i νQ)) ∧ P ≠ ⊥ ∧
    (∀ (g : AdelicGroupPoints K (evenSO K m d)), ∀ x ∈ P, R g x ∈ P) ∧
    (∀ Q : Submodule ℂ (QuotientL2 K (evenSO K m d) T i νQ), Q ≤ P →
      IsClosed (Q : Set (QuotientL2 K (evenSO K m d) T i νQ)) →
      (∀ (g : AdelicGroupPoints K (evenSO K m d)), ∀ x ∈ Q, R g x ∈ Q) →
        Q = ⊥ ∨ Q = P) ∧
    Tu ≠ 0 ∧
    (∀ (g : EvenOrthogonal.MatrixModel.points m du) (y : V),
      (Tu (π g y) : QuotientL2 K (evenSO K m d) T i νQ) =
        R (ofPlace K (evenSO K m d) (.inr u)
          (scaledPointsHomeomorph (.inr u) eu heu heu' du a hd g)) (Tu y)) ∧
    ∀ (y : V) (v : FinitePlace K), v ≠ u → ∀ k ∈ Kf v,
      R (ofPlace K (evenSO K m d) (.inr v) k) (Tu y) = Tu y

/-- **Globalization of square-integrable representations (Arthur, Lemma 2.3.2), quasi-split
`SO_{2m+2}`.** Let `F` be a `p`-adic field, `d_u` a unit of `F` (nonsquare if `m = 0`), `G(F) =
EvenOrthogonal.MatrixModel.points m d_u` the quasi-split special orthogonal group `SO_{2m+2}(F)`
of discriminant `d_u`, and `π` an irreducible representation of `G(F)` on `V` that is square
integrable modulo the center for a Haar measure `ν` on `G(F)/Z(G(F))`. Then there are a number
field `K`, a finite place `u` of `K`, a ring isomorphism `eu : F ≃ K_u` that is a homeomorphism,
a unit `d` of `K` and a unit `a` of `F` with `eu (d_u a²) = d`, and subgroups `Kf v` of
`evenSO K m d (K_v)` at the finite places `v` such that

* for every finite `v ≠ u`, `Kf v` is special maximal compact adapted to the standard torus and
  the standard minimal parabolic (`IsPlaceSpecialMaximalCompact`);
* `Kf v` is the integral subgroup `integralSubgroup K m d v` for all but finitely many `v`;
* for every choice of central split torus data `(T, i, hi, I, e, hc)` of `evenSO K m d` as in the
  Library's quotient `L²` spaces, there are a submodule `P` of `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` and a
  linear map `Tu : V → P` forming a discrete globalization of `π` at `u`
  (`IsDiscreteGlobalization`) whose image is fixed by `Kf v` at every finite place `v ≠ u`. -/
def EvenOrthogonalDiscreteGlobalizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (du : F.Carrierˣ)
    (V : Type w) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (EvenOrthogonal.MatrixModel.points m du) V)
    [MeasurableSpace (EvenOrthogonal.MatrixModel.points m du ⧸
      Subgroup.center (EvenOrthogonal.MatrixModel.points m du))]
    [BorelSpace (EvenOrthogonal.MatrixModel.points m du ⧸
      Subgroup.center (EvenOrthogonal.MatrixModel.points m du))]
    (ν : Measure (EvenOrthogonal.MatrixModel.points m du ⧸
      Subgroup.center (EvenOrthogonal.MatrixModel.points m du)))
    [ν.IsHaarMeasure],
    (m = 0 → ¬ IsSquare du.val) → π.IsIrreducible → IsSquareIntegrableModCenter π ν →
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (u : FinitePlace K)
      (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (heu : Continuous eu)
      (heu' : Continuous eu.symm) (d : Kˣ) (a : F.Carrierˣ)
      (hd : eu ↑(du * a ^ 2) = algebraMap K (placeCompletion K (.inr u)) d)
      (Kf : ∀ v : FinitePlace K, Subgroup (PlaceGroupPoints K (evenSO K m d) (.inr v))),
      (∀ v : FinitePlace K, v ≠ u → IsPlaceSpecialMaximalCompact m d v (Kf v)) ∧
      {v : FinitePlace K | Kf v ≠ integralSubgroup K m d v}.Finite ∧
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ evenSO K m d)
        (hi : Function.Injective (characterRestrict i))
        [(characterRestrict i).range.FiniteIndex]
        (I : Type u) [Fintype I]
        (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
        [(Measure.haar : Measure (normOneSubgroup K (evenSO K m d))).IsMulRightInvariant],
      ∃ (P : Submodule ℂ (QuotientL2 K (evenSO K m d) T i
          (positiveRationalQuotientHaarMeasure K (evenSO K m d) T i)))
        (Tu : V →ₗ[ℂ] P),
        IsDiscreteGlobalization K m d T i hi I e hc u F eu heu heu' du a hd Kf π P Tu

end Langlands.Global.EvenOrthogonalGroupScheme
