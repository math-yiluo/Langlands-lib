# Dilation and endoscopic recursion

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.7 (1)–(3), pp. 700–701, reduce dilation invariance of the
stable unipotent coefficient to invariance of the invariant coefficient
and equality of the proper endoscopic terms. `NonstandardScaleRecursionStatement`
formulates the recursive part of that argument for the coefficients of
`GeometricCoefficients.System`.

Let \(q\ne 0\) be rational and a local unit at every finite place outside
\(V\). Here \(q\) plays the role of \(b\) in (3), after the change of
convention on p. 700. For a Hecke character \(\chi\) unramified at these
places, `Scale.factor` is the product of its components on the principal
idele of \(q\) over all infinite places and the finite places of \(V\).
The statement first asserts that this product is one. All infinite places
are included even when the indexing set \(V\) omits some of them.

`Scale.Pairs` specifies a relation on ordinary tests for each inner entry
and each class. For the application, the two tests represent a Lie test
and its dilation on the relevant class. `Scale.Transfers` requires an
automorphic character as above for each proper endoscopic term. For
each related pair \(f,g\) and each contributing endoscopic class there
must be a related pair \(x,y\) at the lower entry. On every regular row,
the transfer row of \(f\) must equal the stable orbital integral of \(x\),
and that of \(g\) must equal the stable orbital integral of \(y\) times
`Scale.factor`.

Assume this transfer property and stability of the lower coefficients
at every inner entry. Then the invariant coefficients agree on every
related pair if and only if the recursively defined stable coefficients
`System.SA` do. The forward direction uses induction down the proper
endoscopic terms. The converse follows from the same defining equation
once equality holds at all entries. This formulation leaves the choice
of relations, the transfer identities for dilations, stability below
each entry and the invariant trace comparison as separate inputs to the
application in VI.5.7.
