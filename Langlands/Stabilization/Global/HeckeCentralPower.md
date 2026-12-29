# The fixed positive centre of a twisted group

Arthur, *The Endoscopic Classification of Representations*, §3.2,
pp. 136–137, takes trivial central character data in the special cases
of the comparison. For the unitary setting see Mok, *Endoscopic
classification of representations of quasi-split unitary groups*,
arXiv:1206.0882v5, §4.2, pp. 88–90. The invariant height occurs on the
spectral side of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, II, X.5.1, pp. 1204–1206. `HeckeCentralPowerStatement`
is a geometric criterion for this normalization.

Let \(G\) be the connected reductive group underlying the adelic discrete
model \(M\) over a number field \(F\). Denote its canonical central split
torus by \(A\) and its positive adelic subgroup by \(A^+\).
The Hecke datum \(D\) and the model must use the same algebraic twist
\(\theta\). The statement does not assume `TestChart.central`.

## Three sufficient hypotheses

* For some positive integer \(n\), every image \(z\) of a point in
  \(A(F)\) satisfies \((\theta(z)z)^n=1\). This is `Killed` with the
  positivity required separately.
* The centre of \(G(F)\) is finite. Its order works since an automorphism
  carries central points to central points.
* Over a field extension \(E/F\), choose an \(F\)-automorphism \(\sigma\)
  of \(E\), coordinates \(G(F)\simeq\mathrm{GL}_n(E)\) with \(n>0\),
  and an algebraic character of \(G_E\) reading the determinant on the
  extended rational points. The coordinates must carry the twist to
  entrywise \(\sigma\) followed by the pinned inverse transpose.
  This includes the split convention with \(E=F\) and \(\sigma=1\)
  and the conjugate convention over a quadratic extension. The algebraic
  coordinates and their two compatibilities are inputs from the
  realization of the group and twist.

For the last criterion, `fixed` restricts the character over \(E\) to
\(A_E\). Base change is bijective on the character lattice of a split
torus. The restricted character thus descends to \(F\). Naturality of
extension of points and compatibility of evaluation show that its value
at every extended rational point is fixed by \(\sigma\). The matrix of
\(z\) is a scalar \(sI\) by centrality. Consequently
\(\sigma(s^n)=s^n\). The pinned inverse transpose inverts scalar
matrices, so the matrix of \((\theta(z)z)^n\) is the identity.

## From rational points to the trace formula

For each rational character \(\chi\), restriction to \(A\) sends
\(n(\chi\circ\theta+\chi)\) to a character trivial on \(A(F)\).
Those points detect characters and restriction is injective. Applying
the adelic logarithm and cancelling \(n\) gives
\(H_G(\theta x)=-H_G(x)\) for every adelic point. On \(A^+\) the
logarithm is an isomorphism and the twist preserves this subgroup.
Hence the twist inverts \(A^+\), as required by `HeckeCanonicalStatement`,
and `HeckeOrigin.height_zero` gives `Subsingleton M.A`.

Every fixed point in \(A^+\) has zero logarithm and is the identity.
The twist fixes the test subgroup \(D.X\) pointwise, so
\(D.X\cap A^+=1\). In particular if \(D.X\subset A^+\) then \(D.X=1\)
and \(D.\chi\) takes only the value one. No conclusion of triviality
is drawn for arbitrary central characters on the whole adelic centre.
