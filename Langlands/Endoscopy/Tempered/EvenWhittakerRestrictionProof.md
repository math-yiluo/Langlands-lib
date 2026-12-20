# Restricting the even orthogonal Whittaker character

`Langlands.Endoscopy.Tempered.evenWhittakerRestriction` proves
`EvenWhittakerRestrictionStatement` for every field universe. The result
computes the inherited datum on the connected Levi used in AGIKMS §1.8,
p. 27, for the matrix model of the even special orthogonal group. The
proof uses the entry formulas in `IsEvenBlockChart` and `IsEvenWingChart`
and the fact that the charts preserve the identity. In particular, the
calculation applies to every chart in the statement.

## Columns and reflection

`cols g y x` is the entry in row \(x\) and column \(y\), indexed by the
rational basis. The bijection `Comparison.coordEquiv` identifies the
order of the matrix coordinates with `position`. Hence `mem_iff` tests
membership in the upper unitriangular subgroup by agreement with the
identity on and below the diagonal. Write \(e_k\) for the basis vector at
position \(k\), including the first binary vector \(e_m\). By `char_val`
the character is \(\psi\) applied to `total`, the sum of the entries in
rows \(k\) and columns \(k+1\) for \(0\le k<m\).

`reflect_cols` transports conjugation by the rational reflection to these
entries. It multiplies an entry by the product of its row and column
signs. Only the second binary coordinate, at position \(m+1\), has sign
\(-1\). Thus the diagonal stays fixed, vanishing entries are preserved in
both directions and every term of `total` stays fixed.

## The paired GL blocks

For each block \(b\), put \(s_b=\texttt{start}(b)\). Its local index \(i\)
occupies slot \(s_b+i\). A slot \(k<m\) has a left axis at position \(k\)
and a right axis at \(2m+1-k\). In a wing there is also slot \(m\), whose
axes in the binary plane are
\[
 u_m=(1/2,1/(2r)),\qquad v_m=(1/2,-1/(2r)).
\]
Here \(r^2=d\) implies \(r\ne0\) for either choice of root.

To read the left axis at slot \(p\), `read` takes the ordinary row for
\(p<m\) and the functional \((x,y)\mapsto x+ry\) for \(p=m\). It takes
value \(\delta_{pk}\) on each left axis \(u_k\) and zero on each right
axis \(v_k\). Also \(\langle e_q,v_k\rangle=\delta_{qk}\) for \(q\le m\).
In particular \(e_m=u_m+v_m\) pairs with \(v_m\) with coefficient one.
Applying these identities to `Cuts.pairedAction`, `paired_read` obtains
\[
 \operatorname{read}_p(\operatorname{paired}(a)e_q)
 =\sum_{b,i,j}[p=s_b+i]\,[q=s_b+j]\,(a_b)_{ij}.
\]
Slot injectivity (`SplitBC.LeviBlocks.blockPos_injective`) isolates each
entry. For \(j\le i\), both rows used by the functional at \(s_b+i\) lie
on or below the diagonal in column \(s_b+j\) whenever the functional uses
two rows. Consequently `recover` reads the identity entries of every GL
block from an upper unitriangular ambient matrix.

Conversely, `paired_upper` compares the action with the action of the
identity blocks term by term. If \(a_b\) is upper unitriangular, its
entries can differ from the identity only at \(i<j\). The left output is
then at \(s_b+i\), while pairing with the right axis requires input at
position at least \(s_b+j\). For the inverse-transpose term the coefficient
is \((a_b^{-1})_{ji}\), so a difference requires \(j<i\). The input is now
at \(2m+1-(s_b+j)\) and the output is at most \(2m+1-(s_b+i)\). Both
kinds of differences are strictly above the diagonal, including when the
larger slot is \(m\).

For the character, `total_paired` interchanges the sum over ambient rows
with the three sums in `paired_read`. Setting \(p=k,q=k+1\) retains
exactly the terms with \(j=i+1\) in a single block. A row at slot \(m\)
has no successor within its block. Applying \(\psi\) gives the product
of `entrywiseCharacter` values by `entrywiseCharacter_apply`. This proves
the wing formula with the blocks of `c.finish`.

## Ordinary blocks and the residual group

Let \(L=\texttt{c.last}\). The chart formula writes the columns as the sum
of the paired part and `rest`, the residual action supported on the image
of `c.shift` in both indices. `shift_pos` shows that the shift adds \(L\)
to every position, including the two binary positions. On shifted indices
`rest_shift` recovers the residual matrix by `Comparison.specialEquiv`.

The residual part vanishes on columns before \(L\), so `recover` still
applies. Once the GL blocks are upper unitriangular, `paired_upper` lets
us cancel the paired part in the comparison with the identity. By
`rest_upper` the remaining condition is precisely upper unitriangularity
of the residual matrix. Finally `total_rest` reindexes the residual rows
by \(i\mapsto L+i\). Their sum gives the smaller orthogonal character,
which multiplies the GL product by additivity of \(\psi\). The sums over
zero rows are empty, covering both \(L=m\) and \(m=0\).
