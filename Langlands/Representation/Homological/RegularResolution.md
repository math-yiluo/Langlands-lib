# Bounded projective resolutions in the ambient smooth category

`HasFiniteProjectiveModel X` asks for one resolution with two properties.
Each term is finitely generated over the group algebra $\mathbb C[H]$, and
all terms above some natural number are zero. The terms are projective
in the full smooth category. Indeed, `InjectiveResolution (op X)` gives an
augmented cochain complex of injective objects in its opposite category.
Reversing arrows gives a projective resolution of $X$ with the same
nonnegative indices. This convention lets a contravariant Hom act directly
on the cochain complex. Finite generation here allows infinite-dimensional
underlying complex vector spaces.

Three statements separate the finiteness issues.

* `FiniteProjectiveModelOfDimensionStatement` asks to turn finite
  generation and a supplied finite projective dimension into such a
  resolution for a locally compact Hausdorff totally disconnected group
  whose smooth category is Noetherian in Renard's sense. The dimension
  bound refers to the ambient abelian category. The requested resolution
  need only have some finite bound.
* `RationalProjectiveDimensionStatement` asks for a uniform finite bound
  on the projective dimensions of all smooth complex representations of
  $G(k)$ for each connected reductive $G$ over a nonarchimedean local
  field. No particular formula for the bound is asserted.
* `RationalFiniteProjectiveModelStatement` asks for the actual models for
  every finite-length object of $G(k)$ and of the subgroup of $k$-points
  of the dynamic centralizer of every cocharacter. This covers the
  standard Levis and uses their subgroup topologies. The point topology
  on the ambient group is fixed. The carrier universe is `max u v` and
  may be specialized to `max (u+1) v` as in rational Aubert duality.

These are proposition definitions. No building, dimension theorem or
Noetherian hypothesis is assumed in the final statement.

## Mathematical origin

Bernstein, *Representations of p-adic Groups*, notes by Rumelhart,
`bernstein-rumelhart-1992-representations`, SHA-256
`267ace245a9a6e994c78756d82afa1dfba6cdbcc74d79705abdd576fd90c6a86`,
IV §4, Theorem 29 on p. 97, §4.2 on pp. 98–99 and §5.1, Definition 32 on
p. 99, distinguishes bounded cohomological dimension from the existence
of a finite resolution with finitely generated terms. The dimension
statement keeps only the finiteness consequence of Theorem 29. The first
statement isolates the argument suggested by the remark on p. 99. The
intended applications of Noetherianity are to successive kernels of
finite-type projective presentations. The last statement specializes to
finite length, which implies finite generation, and includes the Levi
case by viewing each cocharacter centralizer as a connected reductive
group in its own right.

For comparison, Schneider and Stuhler, *Representation theory and sheaves
on the Bruhat–Tits building*, `schneider-stuhler-1997-building`, SHA-256
`bf8b6a61a3bc11ae1f00e6d14fc48221fbc5efbfb41e8e7e69b2efd88564b5c6`,
III.1.2–III.1.5, pp. 129–130, compute Ext with a central character
fixed. A projective resolution in that category alone would leave open
the split central directions in the ambient category here.
