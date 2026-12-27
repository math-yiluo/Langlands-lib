# Recovering the four restricted-root cases

The orbit formulas are those of Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*, 2006 manuscript, §3.3, pp. 27–28, used in §3.6, pp. 33–34. The application to the fixed-to-quotient map is in *À propos du lemme fondamental pondéré tordu*, §5.3, pp. 150–151.

`DiagramFixedLattice.FirstPairs` describes the first system by a set of root and coroot pairs. For an indivisible restricted representative $a$, write $N$ for its orbit character on the quotient and $u$ for the value of the dual point on its coroot sum. The roots satisfy `DiagramRootOrbit.First`. The attached coroot is the projection of $a^\vee$ if $u=1$, and twice that projection in the other allowed case $u=-1$. The predicate requires equality with this set of pairs. It makes no choice of a barred root. `FirstPairs.tests` projects the equality to first roots and combines it with the signed centralizer test.

`FirstPairs.entry` also uses that signed test to construct one `Entry` for each first root. Write $v$ for the value of the point on $N$ and $r$ for the restriction of $a$. The cases in the proof are

| Restriction | $u$ | $v$ | First root | Barred root | Case |
| --- | --- | --- | --- | --- | --- |
| Nonmultipliable | $1$ | $1$ | $N$ | $r$ | `typeOne` |
| Multipliable | $-1$ | $1$ | $N$ | $r$ | `typeThree` |
| Multipliable | $1$ | $1$ | $2N$ | $r$ | `typeTwoPlus` |
| Multipliable | $1$ | $-1$ | $2N$ | $2r$ | `typeTwoMinus` |

For $v=1$ the indivisibility of the representative gives the positive sign in the centralizer test. In the last case a root restricting to $2r$ has the negative sign. Its norm is $N$ by the double-orbit period identity. This supplies the doubled root in the barred system. In each case the defining norm equality gives the first root evaluation and the pair supplies the first coroot. `Entry.ray` shows that the barred root is on the required ray. These arguments require no prior matching of root indices.
