# A strict chart from local columns and a polarization

This is a derived criterion for the specialization argument in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 7.7.4 and
Lemma 7.7.5. Work with a prime $\ell$ and schemes $X,Y$ whose underlying
topological spaces are Noetherian.

For a morphism $g:Y\to X$, a point $t$ of $Y$, a family of perverse
objects $B_i$ on $X$ and an integer $k$, `HasLocalColumns` asks for
perverse objects $K_i$ on $Y$ with
$$K_i[n-i]\simeq g^*(B_i[-i]),\qquad -k+n=-d.$$
The $K_i$ form an orthogonal sum with finitely many nonzero columns in
one object $R$. On a regular irreducible quasi-compact locally Noetherian
open of dimension $d$ over a field, with generic point mapping to $t$,
restriction preserves the heart and $R$ restricts to an object with
lisse cohomology. The open has Noetherian underlying space. The data
include an intermediate extension functor and the no-boundary condition
on $R$.

`HasPolarizedColumnsAt` requires such a map taking $o,t$ to $x,y$ with
algebraic residue extensions. Use the two comparisons chosen by
`exists_residueComparison` to express the given maps $q,r$ from degree
$-1$ stalks of the acting complex $H$ in the local coordinates of
$\mathcal H^{-1}(g^*H)$. Require `HasPolarizedTatePair` there, including
a common alternating pairing, geometric Chevalley quotients and Tate
polarizations at both points, with radicals equal to the two kernels.
`HasPolarizedColumns` takes $Y$ to be the spectrum of a strictly
henselian local ring with $o$ its closed point. These conditions refer
to neither the cap action nor a choice of specialization.

`HasLocalColumns.chart` assumes stalk row coordinates, generator lifts,
equivariant inclusions and support cap blocks at both points, together
with affine vanishing in the generic row $-k$. For a transport of
geometric germs from $o$ to $t$, assume lifting at $o$ and fibre
comparisons preserving germs and respecting the generic residue action.
The generator lifts imply surjectivity of $q,r$. Germ compatibility
gives tensor compatibility, so `HasIntermediateCaps.of_pull` supplies a
section of $q$ and compares the rows by the same local endomorphisms.
`RespectsResidue.compare_inv` intertwines the coefficient actions in the
inverse coordinates. With the polarized pair, `HasPolarizedTatePair.chart`
then supplies the quotient comparison.

`HasPolarizedColumnsAt.transport` applies this argument to the chosen
comparisons. Under `StrictLocalCapStatement`, `HasPolarizedColumns.chart`
obtains lifting at the closed point and gives `HasStrictTateChart` for
the row $-k$. Existence of the local columns and the polarized pair for
any particular Hitchin fibration remains a separate geometric input.
