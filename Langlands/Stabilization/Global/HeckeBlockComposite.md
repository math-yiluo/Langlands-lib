# Proper tensor components under successive transfers

Suppose a proper endoscopic datum lies below a simple one. Which terms
in its stable expansion can contribute to a given ambient class?
`HeckeBlockCompositeStatement` gives a criterion for finding a lower
pair and for recovering the whole product formula on symmetric tests.
It combines the class transfer of Arthur, *The endoscopic classification
of representations*, §3.3, pp. 138–141, with the proper terms of §3.4,
pp. 149–151, (3.4.8)–(3.4.10). See also Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, arXiv:1206.0882v5,
§4.3, pp. 94–96, (4.3.11)–(4.3.21).

## Two successive transfers

Write \(S:Y\to X\) and \(T:X\to Z\) for the unramified transfers
on classes and \(q=T\circ S\). For a fixed family representing a class
\(d\) of \(Y\), `Chain` asks for two matches at almost every place.
They share an orbit in \(X\). A lift of the final orbit has the two
prescribed twisted lower matrices on a subspace and its quotient, at
each place above the base place. The two lower families are fixed.

Choose any family representing \(S(d)\). The graph of \(S\) gives one
match of families. Away from a finite set, the source orbit in this
match is the prescribed one, and the target orbit agrees with the
chosen representative of \(S(d)\). Both matches of the source have
the same Satake values by pullback. Separation in \(X\) therefore
identifies the intermediate orbit. This proves `intermediate` and
lets `Chain.product` use the chosen family throughout the second
transfer. Given ambient dual charts almost everywhere, the degree
sum, compatibility of the lower sizes and the sum of squared radii,
[the matrix criterion](HeckeBlockMatrices.md) now gives `Pair` at
\(q(d)\).

## Detection and summation

For each source class \(d\), `Rows` assigns a family of linear maps
\(p_{d,i}\) to tensor products of lower symmetric test spaces.
`Expands` requires the following identity on a spanning set \(B\)
of symmetric tests, with unconditional convergence in each row.

\[
  W(f)(d)=\sum_i (S_{L_{d,i}}\otimes S_{M_{d,i}})(p_{d,i}f).
\]

Here the two linear forms are the lower stable class values.
`Matching` requires the preceding block and size data for every pair.
The expansion and these local identifications are inputs. The result
uses the opposite-place identity and \(t\ge 0\) to read the two
labels by [the proper source criterion](HeckeBlockSources.md).

If there were no product source at \(c\), every individual term over
\(q(d)=c\) would vanish. Indeed a nonzero tensor value forces both
lower stable forms to be nonzero. Thus every row in the fibre vanishes
on \(B\). The grouped linear form vanishes on the span, since its
value is the sum of the finitely supported class coefficients in the
fibre. This proves detection. Lower-degree induction and separation
exclude a product source outside the simultaneous parameter image.

To obtain `Factors` with the same tensor maps, `Absolute` requires
summability over the dependent pairs \((d,i)\) in each fibre on \(B\).
Then the sum of the rows is the sum over pairs, and linearity extends
the identity to every symmetric test. In particular, it suffices that
for each test in \(B\) only finitely many source classes have any
nonzero tensor term. The sum of the norms in each row exists, and
these row sums have finite support. Finite support of \(W(f)\) alone
allows cancellations inside infinitely many rows.
