# Roots-of-unity twists of a `μ_m`-graded group after field extension

This module is internal: it introduces no claim taken from an outside source.
Its results are standard facts about the diagonalizable group `μ_m = D(ℤ/m)`
over a field `k`, specialised to the Library's actual automorphic actions.

Let `a` be an action of `μ_m` (the Library's `FiniteOrderAction.rootsGroup k m`)
on a group scheme `G` over `k`, and let `L` be a field extension of `k`. Write
`G_L` and `(μ_m)_L` for the base changes along `algebraBaseMap k L`.

## A rigidity lemma for roots of unity

`isUnit_of_Γevaluation_ne_zero`: a global section of a scheme that is nonzero at
every point is a unit.

`eq_of_pow_eq_one_of_Γevaluation_eq`: let `X` be a scheme in whose residue fields
`m` is nonzero. Two global sections `u`, `w` with `u ^ m = w ^ m = 1` that agree
at every point are equal. The proof puts `v = u · w ^ (m - 1)`, so `v ^ m = 1` and
`v = 1` at every point. The geometric sum `Σ_{i < m} v ^ i` is `m` at every point,
so it is a unit, and `(Σ_{i < m} v ^ i) (v - 1) = v ^ m - 1 = 0` gives `v = 1`.
This handles non-reduced test schemes: it is the unramifiedness of `μ_m` when
`m` is invertible.

## Points of `(μ_m)_L`

For a test scheme `T` over `L` and a point `h` of `(μ_m)_L` on `T`,
`baseChangeRootUnit k L h` is the value at the generator `1 ∈ ℤ/m` of the
character of `ℤ/m` that corresponds to `h` (through `baseChangePointsEquiv` and
`FiniteOrderAction.pointChar`). It is an `m`-th root of unity in `Γ(T, ⊤)`
(`baseChangeRootUnit_pow`). It pulls back along morphisms of test schemes
(`baseChangeRootUnit_comp`) and it determines `h` (`baseChangeRoot_ext`, using
`ofAdd_one_pow_val`: every element of `ℤ/m` is a multiple of `1`).

For `ζ ∈ L` with `ζ ^ m = 1`:

- `rootPointAt k T ζ hζ` is the point `i ↦ ζ ^ i` on `T`. Its generator value is
  the image of `ζ` (`baseChangeRootUnit_rootPointAt`).
- `rootBasePoint k ζ hζ` is this point on `Spec L` itself. Pulled back to any `T`
  it is `rootPointAt k T ζ hζ` (`constantPoint_rootBasePoint`).
- `characterValue_rootBasePoint`: the character of `μ_m` with label `r`
  (`DiagonalizableCharacter.evalCharacter … (ULift.up r)`) takes the value
  `ζ ^ r.val` at the `L`-point `rootBasePoint k ζ hζ` (seen as a point of `μ_m`
  through `Lie.affineBaseChangeEquiv`).

`comp_eq_rootPointAt_of_label` says that points of `(μ_m)_L` are locally
constant. Let `ζ` be a primitive `m`-th root of unity in `L` and let `(m : L) ≠ 0`.
Suppose that on a test scheme `U → T` the label of `h` relative to `ζ` is
constantly `i`. The label is `FiniteOrderAction.rootLabel` of the generator value
and of the image of `ζ`. Then the restriction of `h` to `U` is
`rootPointAt k U (ζ ^ i.val)`. The proof compares generator values with
`eq_of_pow_eq_one_of_Γevaluation_eq`. The residue fields of a scheme over `L`
contain `L`, so `m` is nonzero in each of them.

## The automorphisms `θ_ζ`

`rootTwist a ζ hζ : G_L ≅ G_L` is the automorphism by which the `L`-point
`ζ ∈ μ_m(L)` acts through the base-changed action `a.baseChange (algebraBaseMap k L)`.
It is defined as `AutomorphicAction.basePointIso` at `rootBasePoint k ζ hζ`. On
every test scheme it is the action of the point `rootPointAt k T ζ hζ`
(`comp_rootTwist_hom`).

`targetMapLinear_rootTwist_of_mem_grade`: let `G` be affine and let `X` be in the
grade `grade a r` of `Lie(G)` (the weight space of the character with label `r`;
see `Langlands.Endoscopy.Weighted.GradedNilpotentRaising`). Then the map that
`θ_ζ` induces on `Lie(G_L)` multiplies `lieBaseChange k L G X` by `ζ ^ r.val`.
`lieBaseChange` is the base change of `X` defined in
`Langlands.Endoscopy.Weighted.AssociatedCocharacterData`. That module's
`baseChange_isAffineHom` (the base change of an affine group scheme is affine) is
used here as a local instance. The proof combines
`AutomorphicAction.targetMapLinear_basePointIso`,
`AutomorphicAction.differential_baseChange`, the weight-space condition at the
`L`-point `rootBasePoint k ζ hζ`, and `characterValue_rootBasePoint`.

## Points fixed by every `θ_ζ`

`isFixed_baseChange_of_comp_rootTwist`: suppose `L` contains a primitive `m`-th
root of unity and `(m : L) ≠ 0`. A point `g` of `G_L` with `g ≫ θ_ξ = g` for every
`m`-th root of unity `ξ ∈ L` is fixed by the base-changed action
(`AutomorphicAction.IsFixed`). An arbitrary point `h` of `(μ_m)_L` is decomposed
along its label with `ConstantFinite.hom_ext_of_const`. On each piece `h` is the
point of some `ζ ^ i` (`comp_eq_rootPointAt_of_label`), and that point acts by
`θ_{ζ ^ i}`.

`exists_comp_eq_of_comp_rootTwist` has the same hypotheses on `L`. Let `C` be a
smooth affine group scheme over `k` and let `j : C ⟶ G` represent the fixed
subgroup functor of `a`. Let `φ₀ : 𝔾_m ⟶ G_L` be fixed by every `θ_ξ`. Then `φ₀`
factors as `ψ ≫ (identityComponentι C ≫ j)_L` for some homomorphism
`ψ : 𝔾_m ⟶ (C⁰)_L`. The proof has three steps.

1. The range of `φ₀` lies in the fixed subgroup functor of the base-changed
   action. This uses the previous lemma at the universal point.
2. That functor is the base change of the fixed subgroup functor of `a`
   (`AutomorphicAction.fixedSubgroup_baseChange`), which `j_L` represents
   (`SubgroupFunctor.IsRepresentedBy.baseChange`). So `φ₀` factors through `C_L`
   (`SubgroupFunctor.IsRepresentedBy.factorHom`).
3. `𝔾_m` is connected, so the factor lands in the identity component of `C_L`
   (`IdentityComponent.factor`). That identity component is `(C⁰)_L`
   (`IdentityComponent.baseChangeIso`).

`exists_comp_eq_of_comp_rootTwist_of_isSepClosed` is the same conclusion for a
separably closed `L` and `(m : k) ≠ 0`. It obtains the primitive root of unity
from Mathlib's `HasEnoughRootsOfUnity` instance for separably closed fields.
