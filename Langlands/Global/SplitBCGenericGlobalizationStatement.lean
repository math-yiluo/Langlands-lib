import Langlands.Global.SplitBCGenericParameter
import Langlands.Representation.Smooth.Definitions

/-!
# Globalization with a generic global parameter for split `Sp_{2n}` and `SO_{2n+1}`

This module states, without proof, the form of Arthur's globalization of square-integrable
representations that comes with a generic global parameter. Let `π` be an irreducible
representation of `G(F)`, square integrable modulo the center, where `G = SplitBC.points b n`
and `F` is a `p`-adic field. Then `π` is the component at a finite place `u` of an irreducible
summand `P` of the discrete spectrum of `splitBC K b n` over a number field `K` with `K_u ≅ F`,
unramified at the other finite places (`IsDiscreteGlobalization`). Moreover, for every choice of
data for the cuspidal spectra of the groups `GL_m` over `K`, `P` has a generic global parameter
`Π̇_1, …, Π̇_r` away from `u` (`IsGenericGlobalParameter`). Each `Π̇_j` has a component at `u`:
an irreducible admissible representation of `GL_{N_j}(F)` with a nonzero equivariant map into
`Π̇_j` through `F ≅ K_u`.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, Lemma 2.3.2 (p. 84). It follows from Lemma 6.2.2 (pp. 309–316), whose proof
places `π̇` in the summand `L²_disc,φ̇` of a global parameter `φ̇` by
Corollary 3.4.3 and shows that `φ̇` is generic (pp. 314–315). Corollary 6.2.3 (pp. 316–317) shows that
every localization `π̇_v`, `v ≠ u`, lies in the local packet of `φ̇_v`.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy

namespace Langlands.Global.ClassicalMatrixModel

/-- **Globalization with a generic global parameter (Arthur, Lemma 2.3.2 with Lemma 6.2.2 and
Corollary 6.2.3), split `B` and `C` families.** Let `F` be a `p`-adic field,
`G = SplitBC.points b n` the split group `Sp_{2n}` (`b = .sp`) or `SO_{2n+1}` (`b = .oddSO`), and
`π` an irreducible representation of `G(F)` on `V` that is square integrable modulo the center for
a Haar measure `ν` on `G(F)/Z(G(F))`. Then there are a number field `K`, a finite place `u` of `K`
and a ring isomorphism `eu : F ≃ K_u` that is a homeomorphism, such that for every choice of
central split torus data `(T, i, hi, I, e, hc)` of `splitBC K b n` there are a submodule `P` of
`L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))` and a linear map `Tu : V → P` with

1. `IsDiscreteGlobalization`: `P` is an irreducible closed invariant subspace, `Tu` is nonzero
   and `G(F)`-equivariant through `G(F) ≃ Ġ(K_u)`, and the image of `Tu` is fixed by
   `integralSubgroup K b n v` at every finite place `v ≠ u`;
2. for every family `D` of data for the cuspidal spectra of the groups `GL_m` over `K`, there
   are `r`, positive degrees `N : Fin r → ℕ` and submodules `Π̇_j` of `L²_cusp([GL_{N_j}])` forming a
   generic global parameter of `P` away from `u` (`IsGenericGlobalParameter`), and for every `j`
   an irreducible admissible representation `σ_j` of `GL_{N_j}(F)` on a space `W_j` with a
   nonzero linear map `W_j → Π̇_j` that intertwines `σ_j` with the action of `GL_{N_j}(F)` through
   `eu` and the inclusion at `u`. -/
def SplitBCGenericGlobalizationStatement : Prop :=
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
        IsDiscreteGlobalization K b n T i hi I e hc u F eu heu heu' π P Tu ∧
        ∀ D : ∀ m : ℕ, GeneralLinearCuspidalData K m,
          ∃ (r : ℕ) (N : Fin r → ℕ) (Pc : ∀ j, Submodule ℂ (D (N j)).space),
            IsGenericGlobalParameter K b n T i hi I e hc u P D r N Pc ∧
            ∀ j, ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module ℂ W)
              (σ : Representation ℂ (GeneralLinear (N j) F.Carrier) W) (Tj : W →ₗ[ℂ] Pc j),
              σ.IsIrreducible ∧ Langlands.IsAdmissible σ ∧ Tj ≠ 0 ∧
              ∀ (g : GeneralLinear (N j) F.Carrier) (y : W),
                (Tj (σ g y) : (D (N j)).space) =
                  (D (N j)).action (GeneralLinearCuspidalData.placeInclusion K (N j) u
                    (Matrix.GeneralLinearGroup.map eu.toRingHom g)) (Tj y)

end Langlands.Global.ClassicalMatrixModel
