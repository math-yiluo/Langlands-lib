import Langlands.Automorphic.AssociatedGammaAutomorphicTwist
import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.Global.Factors.CuspidalSupportStatement
import Langlands.Global.HeckeNormPower
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # The local components of the residual spectrum of `GL_n` at the unramified places

The residual spectrum theorem of Mœglin and Waldspurger, read at almost every finite place. A
noncuspidal irreducible closed subrepresentation `P` of canonical `L²([GL_{r+1}])` is the Speh
representation `J(σ, m)` with `m > 1`, for a cuspidal `σ` of `GL_{d+1}` trivial on the positive
split centre and `m (d + 1) = r + 1`: the unique irreducible quotient of the representation
induced from `σ ‖det‖^{(m-1)/2} ⊗ ⋯ ⊗ σ ‖det‖^{(1-m)/2}`. At almost every finite place `v`, the
local component `J(σ, m)_v` is the spherical irreducible subquotient of the induced
representation `i(σ_v ‖det‖^{(m-1)/2}, …, σ_v ‖det‖^{(1-m)/2})`, and it embeds into the
restriction of `P` to `GL_{r+1}(F_v)`.

The module defines the twist character `spehBlockCharacter` of each block and the local
constituent relation `IsResidualSpehLocalConstituent`, and states the proposition. It contains
no proof. The paired Markdown gives the sources. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false

universe uV

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme
open RestrictionSplitCentre
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CompletionPadic (padicField)
open Correspondence (AutomorphicObject sphericalSubgroup IsSubquotientOf)

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

/-- The canonical matrix topology on `GL_n(F_v)`, the one of the correspondence category
`AutomorphicObject (padicField v)`. -/
local instance residualSpehGeneralLinearTopology {F : Type} [Field F] [NumberField F]
    (v : Langlands.Global.FinitePlace F) (n : ℕ) :
    TopologicalSpace (GeneralLinear n (padicField v).Carrier) :=
  (padicField v).canonicalGeneralLinearTopology n

/-- The twist of the block `j : Fin m` of a Speh representation `(σ, m)`: the Hecke character
`‖·‖ ^ ((m + 1)/2 - (j + 1))`, so that the blocks are `σ ⊗ ‖det‖ ^ ((m - 1)/2)`, …,
`σ ⊗ ‖det‖ ^ ((1 - m)/2)`, in this order. -/
abbrev spehBlockCharacter (F : Type) [Field F] [NumberField F] (m : ℕ) (j : Fin m) :
    HeckeCharacter F :=
  HeckeCharacter.normPower F (((m : ℂ) + 1) / 2 - ((j : ℕ) + 1 : ℂ))

/-- **Local constituent of a Speh representation at the unramified places.** Let `S` be an
actual cuspidal realization of `GL_{d+1}` with a spectral presentation `Q` whose finite local
components are irreducible and admissible, and let `m (d + 1) = r + 1` (as the sum `hmd` of the
block sizes). The subspace `P` of `L²([GL_{r+1}])` is a local constituent of the Speh data
`(S, m)` at the unramified places if there is a finite set `E` of finite places such that, for
every finite place `v ∉ E`, there is an irreducible admissible representation `A` of
`GL_{r+1}(F_v)` with

* a nonzero `GL_{r+1}(𝒪_v)`-fixed vector;
* `A` a subquotient of the normalized induced representation `i(π_{0,v}, …, π_{m-1,v})` from
  the standard upper block parabolic with `m` blocks of size `d + 1`, where `π_{j,v}` is the
  local component at `v` of the twist of `Q` by `spehBlockCharacter F m j`;
* an injective intertwining map from `A` to the restriction of `L²([GL_{r+1}])` to
  `GL_{r+1}(F_v)` with values in `P`. -/
def IsResidualSpehLocalConstituent {F : Type} [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] {r m d : ℕ}
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)))))
    (hmd : ∑ _j : Fin m, (d + 1) = r + 1) {S : CuspidalOperatorRealization F d}
    (Q : CuspidalSpectralPresentation.{0, uV} S) (h : HasIrreducibleAdmissibleComponents Q) :
    Prop :=
  ∃ E : Finset (Langlands.Global.FinitePlace F), ∀ v ∉ E,
    ∃ A : AutomorphicObject.{0, 0} (padicField v) r.succPNat,
      Langlands.fixedVectors A.obj.representation (sphericalSubgroup (padicField v) r) ≠ ⊥ ∧
      IsSubquotientOf
        ((padicField v).canonicalNormalizedProductInduced
          ⟨m, fun _ => d + 1, fun _ => Nat.succ_pos _, hmd⟩
          (fun j =>
            (((Q.heckeDeterminantTwist (spehBlockCharacter F m j)).localComponent v).padicObject
              (Q.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents
                (spehBlockCharacter F m j) h v).1
              (Q.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents
                (spehBlockCharacter F m j) h v).2).obj.representation))
        A.obj.representation ∧
      ∃ f : A.obj.representation.IntertwiningMap (canonicalL2LocalAction F r v),
        Function.Injective f.toLinearMap ∧ ∀ x, f.toLinearMap x ∈ P

/-- **The residual spectrum of `GL_n` at the unramified places** (Mœglin–Waldspurger 1989,
Théorème; Getz–Hahn, Theorem 10.8.1). Let `F : Type` be a number field whose adele quotient is
compact and `P` an irreducible closed invariant subspace of canonical `L²([GL_{r+1}])` that is
not contained in the full almost-everywhere cuspidal subspace. Then there are `m > 1` and `d`
with `m (d + 1) = r + 1`, an actual cuspidal realization `S` of `GL_{d+1}` trivial on the positive
split centre, and a spectral presentation `Q` of `S` with carrier universe `uV` and irreducible
admissible finite local components, such that `P` is a local constituent of the Speh data
`(S, m)` at the unramified places. -/
def GeneralLinearResidualSpehConstituentStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))))),
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction F
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
        centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (r + 1)))) P →
    ¬ P ≤ canonicalFullAEL2CuspidalSubmodule F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
      centralSplitTorusCharacter parabolicDynamic
      (isConnectedReductive_generalLinear F (Fin (r + 1))) →
    ∃ (m d : ℕ) (hmd : ∑ _j : Fin m, (d + 1) = r + 1) (S : CuspidalOperatorRealization F d)
      (Q : CuspidalSpectralPresentation.{0, uV} S) (h : HasIrreducibleAdmissibleComponents Q),
      1 < m ∧ CuspidalPairPoles.IsTrivialOnSplitCentre S ∧
        IsResidualSpehLocalConstituent P hmd Q h

end Langlands.Automorphic.DiscreteHeckeIsolation
