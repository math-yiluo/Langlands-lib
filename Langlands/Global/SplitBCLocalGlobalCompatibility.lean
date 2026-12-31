import Langlands.Global.SplitBCGenericParameter
import Langlands.Representation.Smooth.Definitions
import Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalStandardLift

/-!
# Local-global compatibility of a packet system at the place of globalization

For split `Sp_{2m}` and `SO_{2m+1}` over a `p`-adic field `F`, this module defines what it means
for a local packet system `L` over the Weil group of `F`, read on the concrete groups
`SplitBC.points b m F` through identifications `eL`, to be compatible with the generic global
parameters of the globalizations of square-integrable representations, in all degrees below `N`:
this is Arthur's Theorem 1.5.2 at the place `u` of globalization, in the range used in the proof
of Proposition 2.3.1.

Let `π` be an irreducible representation of `G_m(F)`, square integrable modulo the center, of
standard degree below `N`. Let `P` be a globalization of `π` at a finite place `u` of a number
field `K` (`IsDiscreteGlobalization`), `Π̇_1, …, Π̇_r` a generic global parameter of `P` away
from `u` (`IsGenericGlobalParameter`), and `σ_j` the components of the `Π̇_j` at `u`. Then `π`
represents an occurrence in the packet of a tempered parameter `ψ` of `L` whose L-parameter `φ₀`
is equivalent to the direct sum of the L-parameters `ρ_j` that the correspondence `cGL` attaches
to the `σ_j`.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, Theorem 1.5.2 (p. 46), with the global packets `Π̃_ψ = ⊗_v Π̃_{ψ_v}` of p. 45, applied
on p. 85 to the localization at `u` of the generic global parameter of `π̇_-`.
-/

noncomputable section

universe u uP uA v w i g r o a y

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Langlands.PadicField.CanonicalLocalField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.Endoscopy
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.GenericIntertwining Langlands.Correspondence Langlands.Weil.Local

namespace Langlands.Global.ClassicalMatrixModel

/-- Identifications of the groups of the packets of a local packet system `L` over the Weil
group of `F` with the concrete groups `SplitBC.points b m F`: for every `m` and every parameter
`ψ` of the index `b.index m` (`Sp_{2m}` or `SO_{2m+1}`), a topological group isomorphism from the
group of the packet of `ψ` onto `SplitBC.points b m F`. -/
abbrev PacketPointIdentifications {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (b : SplitBC.Family) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) :=
  ∀ (m : ℕ) (ψ : (b.index m : Classification.Index (Quadratic (localWeilGroup F))).Param),
    ((L.table (b.index m : Classification.Index (Quadratic (localWeilGroup F))).extension).group
      ((b.index m : Classification.Index (Quadratic (localWeilGroup F))).key ψ)).X ≃ₜ*
      SplitBC.points b m F.Carrier

/-- **Local-global compatibility at the place of globalization, below `N` (Arthur, Theorem
1.5.2 at `u`).** The local packet system `L` over the Weil group of the `p`-adic field `F`, with
the identifications `eL` of its groups with `G_m(F) = SplitBC.points b m F`, is compatible with
the generic global parameters in degrees below `N` when the following holds for every `m` whose
index `b.index m` has standard degree `< N`.

Let `π` be an irreducible representation of `G_m(F)` on `V`, square integrable modulo the center
for a Haar measure `ν` on `G_m(F)/Z`. Let `K` be a number field, `u` a finite place of `K`,
`eu : F ≃ K_u` a ring isomorphism that is a homeomorphism, `(T, i, hi, I, e, hc)` central split
torus data of `splitBC K b m`, and `P`, `Tu` a globalization of `π` at `u`
(`IsDiscreteGlobalization`). Let `D` be data for the cuspidal spectra of the groups `GL_n` over
`K` and `Π̇_j ⊆ L²_cusp([GL_{N_j}])` (`j < r`) a generic global parameter of `P` away from `u`
(`IsGenericGlobalParameter`). Each `N_j` is positive, and their sum is the standard degree.
The family may be empty in standard degree zero.
For every `j` let `σ_j` be an irreducible admissible representation
of `GL_{N_j}(F)` on `W_j` with a nonzero linear map `T_j : W_j → Π̇_j` intertwining `σ_j` with the
action of `GL_{N_j}(F)` through `eu` and the inclusion at `u` (the component of `Π̇_j` at `u`).
Then there are

* a parameter `ψ` of `b.index m` such that `π` represents, through `eL m ψ`, an occurrence in
  the packet of `ψ` (`RepresentsOccurrence`);
* an L-parameter `φ` of the Weil group of the index such that `ψ` is the class of a tempered
  representative restricting to `φ` (`RepresentsTemperedParameter`), and its form `φ₀` on the
  model `ClassicalReflection.Tower.base F` of the Weil group of `F` (through `baseWeilEquiv F`);
* L-parameters `ρ_j` of degree `N_j` such that `σ_j` is attached to `ρ_j` by `cGL`
  for every `j` (`IsGLParameterOf`),

with `φ₀ ≅ ⊕_j ρ_j`: for an identification `(Σ j, Fin N_j) ≃ Fin d` of coordinates (`d` the
standard degree) and one change of basis `A`, every value of `A φ₀ A⁻¹` is the block diagonal
matrix with blocks the values of the `ρ_j`. -/
def IsLocalGlobalCompatible {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family)
    (cGL : FullMap.{u, uP, uA} F) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (eL : PacketPointIdentifications F b L) (N : ℕ) : Prop :=
  ∀ m : ℕ, (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree < N →
  ∀ (V : Type y) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (SplitBC.points b m F.Carrier) V)
    [MeasurableSpace
      (SplitBC.points b m F.Carrier ⧸ Subgroup.center (SplitBC.points b m F.Carrier))]
    [BorelSpace
      (SplitBC.points b m F.Carrier ⧸ Subgroup.center (SplitBC.points b m F.Carrier))]
    (ν : Measure
      (SplitBC.points b m F.Carrier ⧸ Subgroup.center (SplitBC.points b m F.Carrier)))
    [ν.IsHaarMeasure],
    π.IsIrreducible → IsSquareIntegrableModCenter π ν →
  ∀ (K : Type u) [Field K] [NumberField K] (u : FinitePlace K)
    (eu : F.Carrier ≃+* placeCompletion K (.inr u)) (heu : Continuous eu)
    (heu' : Continuous eu.symm)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ splitBC K b m)
    (hi : Function.Injective (characterRestrict i))
    [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I]
    (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup K (splitBC K b m))).IsMulRightInvariant]
    (P : Submodule ℂ (QuotientL2 K (splitBC K b m) T i
      (positiveRationalQuotientHaarMeasure K (splitBC K b m) T i)))
    (Tu : V →ₗ[ℂ] P),
    IsDiscreteGlobalization K b m T i hi I e hc u F eu heu heu' π P Tu →
  ∀ (D : ∀ n : ℕ, GeneralLinearCuspidalData K n) (r : ℕ) (Nj : Fin r → ℕ)
    (Pc : ∀ j, Submodule ℂ (D (Nj j)).space),
    IsGenericGlobalParameter K b m T i hi I e hc u P D r Nj Pc →
  ∀ (W : Fin r → Type y) [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (σ : ∀ j, Representation ℂ (GeneralLinear (Nj j) F.Carrier) (W j))
    (Tj : ∀ j, W j →ₗ[ℂ] Pc j),
    (∀ j, (σ j).IsIrreducible ∧ Langlands.IsAdmissible (σ j) ∧ Tj j ≠ 0 ∧
      ∀ (g : GeneralLinear (Nj j) F.Carrier) (x : W j),
        (Tj j (σ j g x) : (D (Nj j)).space) =
          (D (Nj j)).action (GeneralLinearCuspidalData.placeInclusion K (Nj j) u
            (Matrix.GeneralLinearGroup.map eu.toRingHom g)) (Tj j x)) →
  ∃ ψ : (b.index m : Classification.Index (Quadratic (localWeilGroup F))).Param,
    RepresentsOccurrence
      (L.table (b.index m : Classification.Index (Quadratic (localWeilGroup F))).extension)
      ((b.index m : Classification.Index (Quadratic (localWeilGroup F))).key ψ) (eL m ψ) π ∧
    ∃ φ : LRep .nonarchimedean
        (b.index m : Classification.Index (Quadratic (localWeilGroup F))).Weil
        (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree,
      RepresentsTemperedParameter (b.index m) ψ φ ∧
      ∃ φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F)
          (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree,
        (∀ (w : (b.index m : Classification.Index (Quadratic (localWeilGroup F))).Weil)
            (x : SL₂), φ.val (w, x) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ w), x)) ∧
        ∃ ρ : ∀ j, LRep .nonarchimedean (ClassicalReflection.Tower.base F) (Nj j),
          -- For every j, the first conjunct of IsGenericGlobalParameter supplies hj.
          -- This proof makes the degree an element of ℕ+ in IsGLParameterOf.
          (∀ j (hj : 0 < Nj j), IsGLParameterOf F cGL ⟨Nj j, hj⟩
            (baseWeilEquiv F).toMulEquiv.toMonoidHom (ρ j) (σ j)) ∧
          ∃ (eσ : (Σ j, Fin (Nj j)) ≃
              Fin (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree)
            (A : ComplexGL
              (b.index m : Classification.Index (Quadratic (localWeilGroup F))).degree),
            ∀ t, ((A * φ₀.val t * A⁻¹ : ComplexGL _) : Matrix _ _ ℂ) =
              Matrix.reindex eσ eσ
                (Matrix.blockDiagonal' fun j => ((ρ j).val t : Matrix _ _ ℂ))

end Langlands.Global.ClassicalMatrixModel
