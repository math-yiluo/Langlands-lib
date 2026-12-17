# Artin and Deligne normalizations of the full local GL correspondence

`Langlands.Endoscopy.GLNormalization.NormalizationStatement` gives the
change of convention in the coordinates of
[`Correspondence.IsFullCorrespondence`](../Correspondence/FullSpecification.md).
Its input is any such family $c$ over a `PadicField` $F$ for any prime $p$.
The parameter and representation carriers have independent universes.
The statement is conditional on the family and makes no existence or
uniqueness assertion for the correspondence.

## Direction and duality

For every $n\geq 1$ the geometric family $c_n$ sends Frobenius-semisimple
Weil–Deligne classes to irreducible admissible smooth complex representation
classes of $\mathrm{GL}_n(F)$. Write $D^\vee$ for `parameterDual F D`.
`AssemblyDual.exists_isDualOf` supplies a class of the required rank, and
`parameterForget_dual` identifies its underlying pair class with the
contragredient, including $-N^t$ on the dual space. This determines the
choice by `Correspondence.parameterForget_injective`.

The definition `artinMap` is $a_n(D)=c_n(D^\vee)$. The paper uses the inverse
bijections `recGL`. In addition to `IsArtinCorrespondence F a`, `Comparison`
requires $a_n(D)$ to be the smooth contragredient of $c_n(D)$ and requires

$$
 a_n^{-1}(\pi)=(c_n^{-1}(\pi))^\vee=c_n^{-1}(\pi^\vee).
$$

The last equality holds for every class related to $\pi$ by `IsSmoothDual`.

## The five clauses

Let $e=r_D^{-1}:W_F^{\rm ab}\to F^\times$ be the geometric reciprocity
candidate. `IsArtinCorrespondence` requires rankwise bijectivity and the
following properties, with one geometrically normalized $e$.

1. `artinReciprocity` gives $e_A(w)=e(w)^{-1}$, again a continuous
   multiplicative equivalence. `RankOneCompatibility` sends the parameter of
   $\chi\circ e_A$ to the class of $\chi$. `ReciprocitySquare` also states
   $e_A^{-1}(x)=e^{-1}(x^{-1})$ and that the inverse of the chosen geometric
   Frobenius maps under $e_A$ to an element of $F^\times$
   of valuation one. For every quasi-character $\chi$ the pullback is the
   inverse of $\chi\circ e$. The square exhibits the two corresponding
   zero-monodromy classes $D,D^\vee$ with $a_1(D^\vee)=c_1(D)$ representing
   the same $\chi$. The maps on the Weil group here include abelianization.
2. `ArtinFactorCompatibility` uses one geometric common-closure system with
   base component $e$. For each pair $X,Y$ of underlying classes use
   $L_A(X\otimes Y)=L_D((X\otimes Y)^\vee)$ and
   $\epsilon_A(X\otimes Y,\psi)=\epsilon_D(X^\vee\otimes Y^\vee,\psi)$.
   These dual inputs agree by `WeilDeligneRepresentation.dualClass_tensorClass`.
   This extends the Weil convention of
   [`FrobeniusConvention`](FrobeniusConvention.md) to pairs by duality.
   The geometric determinant acts on inertia invariants of the monodromy
   kernel of the dual tensor. Simply inverting Frobenius on the original
   kernel could select a different weight. The epsilon predicate retains
   the bottom-field restrictions, transported character and self-dual
   measure, geometric Frobenius and the full monodromy correction of
   [`ArithmeticFactors`](../Correspondence/ArithmeticFactors.md).
   `ArtinFactorsAt` requires a self-dual measure to exist and for each
   such measure gives a common reciprocal polynomial and a common epsilon
   monomial $z_1q^{-z_2s}$ with the original JPSS relations. The family
   works for every nontrivial additive character, as in the geometric
   specification. The change of convention keeps $\psi$ fixed.
3. `TwistCompatibility` matches the parameter twist by $\chi\circ e_A$
   with the representation twist by $\chi\circ\det$ for every quasi-character.
4. `DeterminantCompatibility` requires the scalar at $e_A(w)$ to act by
   $\det D(w)$ on $a_n(D)$.
5. `DualCompatibility` uses the dual pair and the smooth contragredient
   for the Artin family itself.

## Source and scope

This statement is derived from Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The Euler comparison is in F.1, pp. 202–203, reciprocity in F.2, pp. 203–205,
the epsilon convention in F.3, pp. 205–206, and the five conditions and
switch in F.4, pp. 206–207. The corresponding text is in `2410.13504.tex`,
lines 14781–15055 of `agikms-2410-13504-v3`, file SHA-256
`079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`.

F.4 displays parameters on $W_F\times\mathrm{SL}_2(\mathbb C)$. This file
uses the Library's pair classes throughout. A comparison in the displayed
coordinates would also require identifying the semisimple parameter classes
via [`wdClass`](Parameter/WeilDelignePair.md) with the geometric norm,
proving bijectivity and compatibility with the operations and factors.
The root derivative there uses the Deligne factor. No Arthur factor occurs
in the five clauses, and taking the contragredient does not interchange the
two factors of an Arthur parameter. This file states the comparison on
pairs without proving it.
