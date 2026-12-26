# The neutral fixed torus of a torus automorphism with a regular fixed direction

The module `Langlands.Endoscopy.Weighted.DiagramExistenceFixed` constructs the
torus `W` of a rational diagram from a maximal torus with an automorphism that
fixes a regular cocharacter.

## Statement

`DiagramExistence.exists_fixedTorus`: let `F` be a field of characteristic zero,
`s : S ⟶ G` a maximal torus of a group scheme `G` over `F` (`IsMaximalTorus s`)
and `β` an automorphism of `S` with `HasFixedRegularDirection s β`: there is a
cocharacter `ν` of `S` over the separable closure `F^sep` with `ν ≫ β = ν` whose
torus centralizer in `G_{F^sep}` is represented by `s_{F^sep}`. Then there are a
commutative group scheme `W` over `F` and a homomorphism `w : W ⟶ S` with

- `IsTorus W`;
- `IsConnectedFixed β w`: `W` is connected and `w` is an open subgroup of a
  representative of the fixed subgroup functor of `β`;
- `(torusCentralizer (w ≫ s)).IsRepresentedBy s`: the centralizer of `W` in `G`
  is `S`.

Classically: the identity component `W = (S^β)°` of the fixed group is a torus
(a smooth connected closed subgroup of a torus), and since it contains the image
of the regular cocharacter `ν`, its centralizer is contained in the centralizer of
`ν`, which is `S`. These are the standard facts on diagonalizable groups, tori
and their centralizers (Borel, *Linear Algebraic Groups*, 2nd ed., Chapters III
and IV).

## Proof

`W` is the identity component of a smooth affine representative `H ⟶ S` of the
fixed subgroup functor of `β`, which exists in characteristic zero
(`exists_smooth_fixed`); `w` is `identityComponentι H ≫ j`. It is a closed
immersion, hence a monomorphism, so `W` is commutative
(`isCommMonObj_of_mono`). `IsConnectedFixed β w` holds by definition.

**`W` is a torus.** Let `K` be a field over which `S` splits (part of
`IsTorus S`). The base change of `w` to `K` is a closed subgroup of the split
torus `S_K` (`IsClosedSubgroup.baseChange`), and `W_K` is smooth and connected
(the base change of an identity component is connected, an instance of the
module `Langlands.GroupScheme.IdentityComponent`). The private lemma
`isSplitTorus_of_closed` shows that a smooth connected closed subgroup of a
split torus is a split torus: it is diagonalizable with a finitely generated
character group `Λ` (`exists_diagonalizableIso_of_isClosedSubgroup_splitTorus`),
`Λ` is free because the group is smooth and connected
(`Diagonalizable.free_of_smooth_connected`), and a diagonalizable group with free
character group is split (`Diagonalizable.isSplitTorus`). So `W_K` is split and
`W` is a torus.

**The centralizer.** `s` is a closed subgroup, hence a monomorphism.

- `range s ≤ torusCentralizer (w ≫ s)`: points of `S` commute with points of `W`
  because `S` is commutative, and `s` preserves commuting pairs
  (`FixedLeviCentralizerProof.commute_comp_hom`).
- `torusCentralizer (w ≫ s) ≤ range s` is checked after base change to `F^sep`
  (`SubgroupFunctor.le_range_of_baseChange_le`, using that `Spec F^sep → Spec F`
  is fpqc, `fieldExtension_fpqc`). Both sides commute with base change
  (`torusCentralizer_baseChange`, `SubgroupFunctor.range_baseChangeHom`). The
  regular cocharacter gives `range s_{F^sep} = torusCentralizer (ν ≫ s_{F^sep})`.
  `IsConnectedFixed` is stable under base change
  (`IsConnectedFixed.baseChange`), and the fixed cocharacter `ν` from the
  connected group `𝔾_m` lifts to `ν' : 𝔾_m ⟶ W_{F^sep}` with `ν' ≫ w = ν`
  (`FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed`). Hence a point
  that commutes with all points of `W_{F^sep}` commutes with all points of `ν`,
  which is the required containment.
