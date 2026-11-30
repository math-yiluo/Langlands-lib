# The rational diagonal in the adelic linear cover

The data are a field \(F\), fields \(E_i\) with subrings \(O_i\), and
a scalar diagonal: a ring homomorphism from \(F\) to the restricted
product of the \(E_i\) with respect to the \(O_i\).
`adeleDiagonalAt` is its component at one place.

For each rational matrix, the entries of the matrix and of its inverse
are integral at almost every place, since there are only finitely many
entries. So the local matrices lie in the integral general linear
groups \(\mathrm{GL}_r(O_i)\) at almost every place. Membership in the
chosen levels \(K_i\) is a further hypothesis: `adelicLinearDiagonal`
assumes that \(\mathrm{GL}_r(O_i)\le K_i\) at almost every place, and
under that containment it is the homomorphism from
\(\mathrm{GL}_r(F)\) to the restricted product of the
\(\mathrm{GL}_r(E_i)\) with respect to the \(K_i\). Evaluation at one
place proves `adelicLinearDiagonal_injective`, because the scalar maps
are homomorphisms of fields. `eventually_inv_degree_mem` states that the
inverse of a natural number is integral at almost every place; it is the
scalar diagonal of the rational inverse.

`determinantEmbedding_map` proves that the determinant embedding
commutes with scalar extension. `adelicKPRationalSplitting` is the
rational lift to the determinant-twisted adelic cover of
\(\mathrm{GL}_r\). Its hypotheses are:

- the cofinite containment \(\mathrm{GL}_r(O_i)\le K_i\) above;
- compatibility of levels: the determinant embedding maps \(K_i\) into
  the special-linear level \(J_i\) at every place;
- restricted-product cocycle data on the \(\mathrm{SL}_{r+1}(E_i)\)
  with levels \(J_i\), that is, local cocycles trivial on the levels;
- local symbol triviality: bimultiplicative symbols \(H_i\) with
  \(H_i(\det g,\det h)=1\) for \(g,h\in K_i\), which makes the
  determinant twist of exponent \(c+1\) trivial on the levels;
- a rational splitting of the special-linear adelic cover whose base
  component at each place is the scalar extension of the matrix;
- the product formula \(\prod_i H_i(a,b)=1\) on rational units.

The determinant embedding identifies the base coordinates of the
special-linear splitting composed with the rational determinant
embedding, and the product formula applied to the two determinants
cancels the twist. `adelicKPRationalSplitting_injective` follows from
injectivity of the diagonal.

Kazhdan and Patterson, *Metaplectic forms*, §0.2, printed pp. 49–50
(PDF pp. 16–17), construct the adelic extension of the general linear
group and announce its rational lift. They prove the lift on printed
p. 51 (PDF p. 18) by sections on the rational Borel subgroup and on
Weyl representatives, the Bruhat decomposition and reciprocity. The
reduction here to a supplied special-linear splitting through the
determinant embedding is a derived arrangement of that result and is not
the argument printed there.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
