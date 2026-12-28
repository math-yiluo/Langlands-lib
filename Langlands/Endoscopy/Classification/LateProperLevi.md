# The proper Levi terms at an elliptic parameter

`LateProperLeviStatement` formalizes the argument on p. 418 of Arthur,
*The Endoscopic Classification of Representations*, between (7.4.7) and
(7.4.8), and on p. 239 of Mok, *Endoscopic classification of representations
of quasi-split unitary groups*, before (8.4.3). The spectral expansion in
Arthur (4.1.1) includes proper Levi terms even though it is the discrete
part of the trace formula. At an elliptic parameter the proper selections
are empty, so these terms disappear before one extracts any local characters.

Let $P$ be the ambient Hecke parameter data over $K/F$ in standard degree
$N$, with cuspidal duality `A` (conjugate duality in the unitary case).
Let $\psi$ be a self-dual formal sum of degree $N$ which is `Elliptic`,
so its blocks are distinct and individually fixed by duality. Take the
radius $P.t(\psi)$ and the ambient class $P.c(\psi)$. Assume

* `R.Below N`, support of the stable and invariant distributions and of
  the discrete spectrum in the indicated family of strictly lower degrees,
* `P.Separates`, separation of the unramified Frobenius classes by the
  standard characteristic polynomials outside a finite set, and
* injectivity of `P.c` on the ambient linear parameters.

Then `P.LeviSource` is impossible at this radius and class. A source
would give a positive-degree GL part, together with either no residual
factor or a strictly smaller discrete label, and the direct-sum identities
for their archimedean and unramified data.

For any `HeckeLevi H`, joint data `J` at level set $S$, and class map
$q$ into the ambient classes, assume `H.Sources` there. This is the
factorization input for each nonempty proper selection in the fibre
$T$ defined by that radius and the class map $q\circ\mathrm{classOf}$.
Then `H.EmptyProper J T` holds and `H.remainder J T f` is zero for every
level test $f$. This is the weighted sum of the proper traces in
`HeckeLevi.Comparison`, including the regular-class coefficients.

The argument applies in every degree allowed by `HeckeParameter`. It
does not require a residual factor of positive degree when the GL part
and its dual fill the whole standard representation. For `GlobalPacket.Blocks`
the ellipticity condition is `Blocks.elliptic` on `fixedData`. In a larger
cuspidal system one must identify the global parameter with its image
there and check ellipticity in that system. The statement does not construct
the Hecke data or establish the factorization input for a particular group.
