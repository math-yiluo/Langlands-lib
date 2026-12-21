# The interchange in split dimension four moves the extended Levi

`Langlands.Endoscopy.ClassicalTits.Four.obstruction` proves
[`ObstructionStatement`](TitsObstruction.md). The example comes from comparing
the extension of the Levi in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.2, pp. 16–17, with the Weyl set defined by connected
Levis in §1.7, pp. 23–24 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The
argument below is a direct matrix computation in the rational model and does
not follow a proof in that paper.

## The root-datum part

The level is $(1,0)$ with the identity signed permutation, and the interchange
is the unsigned swap of the two indices. `level_standard` and `level_pos`
(the level has no positive Levi coroots) are decided by computation.
`level_relative` checks the three clauses of `Levi.Relative`: the first is
vacuous, the action on the identity is the identity, and the positive set is
empty. `level_not_fullRelative` evaluates the last clause of `FullRelative`
at the index $1$, which the swap sends to $0$.

## Coordinates and the interchange matrix

Write $e$, $x$, $y$, $f$ for the indices `.inl (some 0)`, `.inl none`,
`.inr none`, `.inr (some 0)` of `EvenOrthogonal.Index 1`. Here $\{e,f\}$ is
the hyperbolic pair of the flag line and $\{x,y\}$ is the binary plane, whose
two axes $\epsilon$ exchanges. `splitMatrix F` is the matrix with entries

$$A_{ex}=1,\quad A_{xe}=-1,\quad A_{fy}=1,\quad A_{yf}=-1$$

and zero elsewhere, so $Ax=e$, $Ae=-x$, $Ay=-f$ and $Af=y$.
`matrix_coord` identifies it with the interchange matrix of `TitsMatrix` read
through `coord`: `row_coord` finds the row of the nonzero entry of each column
by decision, and `coeff_coord` evaluates the four coefficients from the
crossing numbers $1$ and $0$ of the two indices. Direct entry computations give

$$A^{\mathsf T}JA=J,\qquad AA^{\mathsf T}=A^{\mathsf T}A=1,\qquad A^2=-1,
  \qquad \det A=1,$$

where $J$ is the polar matrix of the split form. The determinant is computed
from the block upper-triangular shape of $A$ (`splitMatrix_det`).

## Group facts from the source realization

Take $F$ of characteristic zero and the splitting root $1$ of $d=1$. Every
group fact is read off from published theorems about `sourceMatrix 1`:
[`sourceStatement`](EvenOrthogonalSource.md) makes it an injective
multiplicative map that sends $\epsilon$ to the exchange of the middle axes,
computes the determinant, and characterizes its image as the matrices
preserving $J$ that satisfy the Galois conditions;
[`pairNormalizerStatement`](EvenOrthogonalPairNormalizer.md) characterizes
the standard torus $T^\circ$ as the elements whose source matrix is diagonal.
Over $K=F$ the Galois conditions hold for the rational matrix $A$, so
`exists_interchange` produces $g$ with source matrix $A$. Then $g$ is special
because $\det A=1$, and $g^{-1}$ has source matrix $A^{\mathsf T}$.

## The flag

For the flag $s$ with only the line cut, `flag_connectedM` proves
$M^\circ(s)=T^\circ$. One inclusion is part of
[`standardFlagStatement`](EvenOrthogonalStandardFlagProof.md). Conversely, an
element of $M^\circ(s)$ stabilizes the flag line and the opposite line; with
the zero subspaces of the two flags this is the membership in the standard
Borel and its opposite that defines $T^\circ$. The flag has no wing, so it is
stable, and [`parabolicComponentStatement`](EvenOrthogonalParabolicComponentProof.md)
gives $M(s)=T^\circ\sqcup T^\circ\epsilon$. In particular
$\epsilon\in M(s)$.

## The obstruction

Every $z\in M(s)$ has source matrix $D$ or $D\,S$ with $D$ diagonal and $S$
the exchange of the middle axes, so its entry in row $f$ and column $e$
vanishes (`levi_entry`). For $m\in T^\circ$ with diagonal source matrices
$D=\operatorname{diag}(d)$ of $m$ and $D'=\operatorname{diag}(d')$ of
$m^{-1}$, the source matrix of $(gm)\epsilon(gm)^{-1}$ is
$ADSD'A^{\mathsf T}$, whose entry in row $f$ and column $e$ equals
$d_y d'_x$ (`conj_swap_entry`). Since $DD'=1$, both factors are units, so
this entry is nonzero and the conjugate lies outside $M(s)$ (`conj_entry`).

## The remaining clauses

Conjugation by $A$ or $A^{\mathsf T}$ keeps diagonal matrices diagonal, so $g$
normalizes $T^\circ$ (`interchange_normalizes`). The source matrix of $g^2$ is
$A^2=-1$. It is diagonal, so $g^2\in T^\circ$; it is central among matrices,
so injectivity of the source map gives $g^2h=hg^2$ for every $h$, in
particular for $h\in M(s)$; and $g^4$ has source matrix $1$, so $g^4=1$.
`fails` assembles these facts into `Fails F`, and `obstruction` combines it
with the root-datum part.
