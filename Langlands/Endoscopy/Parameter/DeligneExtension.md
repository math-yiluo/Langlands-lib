# First columns and uniqueness of Deligne parameters

`WDClassInjectiveStatement` asks for injectivity of `wdClass` from
`WeilDelignePair` for every topological group $W$, rank $N$, positive Weil
norm $\nu$, matching complex character $\chi$ and algebra equivalence from
complex $N$ by $N$ matrices to the endomorphisms of a finite-dimensional
complex space $V$. The universes of $W$ and $V$ are independent. This is the
uniqueness part of the coordinate comparison, formulated in the generality
suggested by the construction. A pair isomorphism should suffice to recover
the simultaneous conjugacy class. The isomorphism itself need not intertwine
all of $\mathrm{SL}_2$. This is an internal statement about the Library's
concrete quotients.

## An extension lemma

For a prospective conjugator $A$, consider the entries of
$\psi(1,s)A\phi(1,s^{-1})$. They are polynomial in the entries of $s$ since
inversion on $\mathrm{SL}_2$ is the adjugate. When $A$ intertwines the upper
unipotents these functions are unchanged by right multiplication by them.
The following elementary observation lets one specialize such a function at
the zero column.

`DeligneExtension.Regular.extend` proves that any regular function with
this invariance is a continuous function of the first column, extending to
all of $\mathbb C^2$. Indeed, two determinant-one matrices with the same
first column differ on the right by an upper unipotent. For a column $(x,y)$
with $x\ne 0$ choose second column $(0,x^{-1})$. By polynomial induction
the result is a polynomial in $y$ of uniformly bounded degree $d$. Interpolate
at $1,\ldots,d+1$. At each node the other chart, with second column
$(-y^{-1},0)$, gives continuous values even when $x=0$. The interpolating
formula thus extends continuously to the whole plane. For any fixed
$y\ne 0$ it agrees with this second chart by density of the nonzero $x$.
This lemma and its proof use only the matrix description in `LocalGL` and
polynomial interpolation.
