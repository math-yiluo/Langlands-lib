# Uniformizer parameters for the adjoint action

This module derives three facts about the lattice family used in Cartan
truncation. Let $i:S\to G$ be a maximal split torus, $L=X_*(S)$, and
$A(y)=i(y(\pi))$ for the chosen uniformizer $\pi$. Thus $A$ is the family
`uniformizerPowers` evaluated on the multiplicative copy of $L$.

## Compact cover

In `compact_cover`, choose the special compact subgroup $H$ and centralizer
comparison supplied by `jointSpecialCompactBasisExistence` for a generic
cocharacter. The theorem `rationalPositiveCartanCover` gives a finite set
$J$ of centralizer elements and a factorization of each group element as
$k f A(y) l$ with $k,l\in H$ and $f\in J$. We only need the fact that
the torus parameter is in the image of the uniformizer section. Enlarging
to $R=HJ\cup H$ gives a cover by $R A(y) R$.

## Separating double cosets

`separated_parameters` uses a closed matrix representation $\rho$. The
split torus diagonalization theorem `exists_hasTorusCharacterDiagonal`
gives one conjugate representation $\sigma$ with

$$
\sigma(A(y))=\operatorname{diag}(\pi^{\langle\chi_j,y\rangle})_j.
$$

This follows by evaluating the diagonal characters on the lattice section
in `power_matrix`. For all elements of a sufficiently small compact open
subgroup $K$, each diagonal entry of $\sigma$ has absolute value one.
Indeed each entry differs from one by less than one near the identity,
and van Dantzig's theorem gives such a subgroup in that neighborhood.

If $A(x)=kA(y)l$ with $k,l\in K$, compare the diagonal entries of
$\sigma(A(x))\sigma(l^{-1})=\sigma(k)\sigma(A(y))$. Their absolute
values give equality of the integer exponents because $0<|\pi|<1$.
Thus the two diagonal matrices coincide. The representation is injective
on points, so $A(x)=A(y)$. To conclude $x=y$, `injective_parameters`
first cancels $i$ and evaluates the character valuations of both section
points. These are the pairings of $x$ and $y$ with every character of $S$.
The perfect pairing of the split torus lattices separates the cocharacters.

## Adjoint coordinates

`adjoint_coordinates` applies the same diagonalization to the adjoint
representation in finite Lie coordinates. `OrbitMeasuresProof.coord_smul`
identifies its matrix action with the given action on the Lie algebra.
`coord_change` composes the coordinates with the linear equivalence given by
the conjugating matrix. In the resulting coordinates $e$, evaluation at
$-y$ gives

$$
e(A(y)^{-1}v)_j=\pi^{-w_j(y)}e(v)_j,\qquad w_j(y)=\langle\chi_j,y\rangle.
$$

The weights here belong to the adjoint representation. Only the separation
argument needs a faithful representation.
