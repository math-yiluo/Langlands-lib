import Langlands.Global.EvenOrthogonalGenericParameter
import Langlands.Representation.Smooth.Definitions

/-!
# Globalization with a generic global parameter for quasi-split `SO_{2m+2}`

This module states, without proof, the form of Arthur's globalization of square-integrable
representations that comes with a generic global parameter, for the quasi-split even special
orthogonal groups in the simple elliptic range (excluding split `SO₂`).
Let `π` be an irreducible representation of `G(F) =
EvenOrthogonal.MatrixModel.points m d_u`, square integrable modulo the center, where `F` is a
`p`-adic field. Then `π` is the component at a finite place `u` of an irreducible summand `P` of
the discrete spectrum of `evenSO K m d` over a number field `K` with `K_u ≅ F` and `d = d_u a²`
in `K_u`, with vectors fixed by special maximal compact subgroups `Kf v` at the other finite places
(`IsDiscreteGlobalization`). Moreover, for every choice of data for the cuspidal spectra of the
groups `GL_n` over `K`, `P` has a generic global parameter `Π̇_1, …, Π̇_r` away from `u` for the
subgroups `Kf v` (`IsGenericGlobalParameter`). Each `Π̇_j` has a component at `u`: an irreducible
admissible representation of `GL_{N_j}(F)` with a nonzero equivariant map into `Π̇_j` through
`F ≅ K_u`.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, Lemma 2.3.2 (p. 84). It follows from §6.2, Lemma 6.2.2 (pp. 309–310), whose proof
(pp. 310–316) places `π̇` in the summand `L²_disc,φ̇` of a global parameter `φ̇` by
Corollary 3.4.3 and shows that `φ̇` is generic (pp. 314–315). Corollary 6.2.3 (pp. 316–317) shows that
every localization `π̇_v`, `v ≠ u`, lies in the local packet of `φ̇_v`.
-/

noncomputable section

universe u w uP uA

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy

namespace Langlands.Global.EvenOrthogonalGroupScheme

/-- **Globalization with a generic global parameter (Arthur, Lemma 2.3.2 with Lemma 6.2.2 and
Corollary 6.2.3), quasi-split `SO_{2m+2}`.** Let `F` be a `p`-adic field,
`d_u` a unit of `F` (nonsquare if `m = 0`),
`G(F) = EvenOrthogonal.MatrixModel.points m d_u` the quasi-split special orthogonal group
`SO_{2m+2}(F)` of discriminant `d_u`, and `π` an irreducible representation of `G(F)` on `V` that
is square integrable modulo the center for a Haar measure `ν` on `G(F)/Z(G(F))`. Then there are a
number field `K`, a finite place `u` of `K`, a ring isomorphism `eu : F ≃ K_u` that is a
homeomorphism, a unit `d` of `K` and a unit `a` of `F` with `eu (d_u a²) = d`, and subgroups
`Kf v` of `evenSO K m d (K_v)` at the finite places `v` such that

* for every finite `v ≠ u`, `Kf v` is special maximal compact adapted to the standard torus and
  the standard minimal parabolic (`IsPlaceSpecialMaximalCompact`);
* `Kf v` is the integral subgroup `integralSubgroup K m d v` for all but finitely many `v`;
* for every choice of central split torus data `(T, i, hi, I, e, hc)` of `evenSO K m d` as in the
  Library's quotient `L²` spaces, there are a submodule `P` of `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` and a
  linear map `Tu : V → P` with
  1. `IsDiscreteGlobalization`: `P` is an irreducible closed invariant subspace, `Tu` is nonzero
     and `G(F)`-equivariant through `scaledPointsHomeomorph`, and the image of `Tu` is fixed by
     `Kf v` at every finite place `v ≠ u`;
  2. for every family `D` of data for the cuspidal spectra of the groups `GL_n` over `K`, there
     are `r`, positive degrees `N : Fin r → ℕ` and submodules `Π̇_j` of `L²_cusp([GL_{N_j}])` forming a
     generic global parameter of `P` away from `u` for the subgroups `Kf v`
     (`IsGenericGlobalParameter`), and for every `j` an irreducible admissible representation
     `σ_j` of `GL_{N_j}(F)` on a space `W_j` with a nonzero linear map `W_j → Π̇_j` that
     intertwines `σ_j` with the action of `GL_{N_j}(F)` through `eu` and the inclusion at `u`. -/
def EvenOrthogonalGenericGlobalizationStatement : Prop :=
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
        IsDiscreteGlobalization K m d T i hi I e hc u F eu heu heu' du a hd Kf π P Tu ∧
        ∀ D : ∀ n : ℕ, GeneralLinearCuspidalData K n,
          ∃ (r : ℕ) (N : Fin r → ℕ) (Pc : ∀ j, Submodule ℂ (D (N j)).space),
            IsGenericGlobalParameter.{u, w, uP, uA} K m d T i hi I e hc u Kf P D r N Pc ∧
            ∀ j, ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℂ W)
              (σ : Representation ℂ (GeneralLinear (N j) F.Carrier) W) (Tj : W →ₗ[ℂ] Pc j),
              σ.IsIrreducible ∧ Langlands.IsAdmissible σ ∧ Tj ≠ 0 ∧
              ∀ (g : GeneralLinear (N j) F.Carrier) (y : W),
                (Tj (σ g y) : (D (N j)).space) =
                  (D (N j)).action (GeneralLinearCuspidalData.placeInclusion K (N j) u
                    (Matrix.GeneralLinearGroup.map eu.toRingHom g)) (Tj y)

end Langlands.Global.EvenOrthogonalGroupScheme
