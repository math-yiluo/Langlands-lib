# Polynomial translation on compact charts

Let \(K=\mathrm{GL}_N(\mathcal O_F)\). For a group element \(g\) and a
character parameter, `compactChartTranslation` is a linear operator on
functions from \(K\) to the block tensor product. An equivalence identifies
the indexing of the blocks with that of the parameters.

The construction chooses a representative of each coset \(xK\) and an
Iwasawa factorization of that representative. This fixes a parabolic factor
\(q\) on the whole coset, so \(q^{-1}x\) belongs to \(K\). To evaluate the
translated chart at \(k\), take \(x=kg\) and apply the inducing action at
parameter zero, evaluated at \(q\), to the chart value at \(q^{-1}x\). The
character evaluated on the tuple of diagonal block determinants of \(q\)
multiplies this vector.

At the character of a complex parameter, the scalar evaluation is the
parabolic parameter twist. Covariance of the induced section gives the
value at \(kg\). This proves that the chart formula agrees with right
translation on the restrictions of actual sections.

Since \(K\) is open, the coset space \(G/K\) is discrete. The image of \(Kg\)
in it is compact and therefore finite. For each of its cosets, take the
untwisted translated chart on the points \(k\) mapping to that coset and
zero elsewhere. These fixed chart vectors give a finite expansion of the
translated chart with one regular scalar coefficient per coset. This proves
vectorwise polynomiality on the full character space.
