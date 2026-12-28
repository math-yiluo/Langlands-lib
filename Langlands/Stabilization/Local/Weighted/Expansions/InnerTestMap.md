# One restriction map for ordinary, stable and parabolic orbital forms

`InnerTestMapStatement` gives the restriction and distribution maps
of Mœglin–Waldspurger, volume I, III.2.4, pp. 326–327, and the raw
weighted orbital comparison in III.2.7, pp. 338–339, in the rational
chart of III.2.3.

The two `SourceSpace` objects over a non-archimedean local field of
characteristic zero have `StableSource` data. These include quasi-split
groups, geometrically inner twists, trivial characters, coherent
measures and regular stable transversals. The ambient twist is the
identity. The chart $j$ identifies the twisted space with the fibre
at $d$ in the fppf exact sequence $G\to H\to D$, with $D$ a torus.
Left and twisted right multiplication are carried to ordinary
multiplication via the closed inclusion $i$, and the image of the
rational centre together with $d$ generates $D(F)$.

The measures use the same Haar measure on $D(F)$ in the two compact
open volume formulas of `MeasuredFibre`. One formula is for the groups,
the other for the full centralizers of matching regular points.
The latter quantifies over proofs of regularity of the image. Existence
of such a proof follows from the scheme data. The ambient Haar measure
is right invariant.

The conclusion constructs a measured inclusion $A$ and a single
restriction $P$ of compact tests and invariant classes. The formula is
$P(f)(x)=f(j(x))$. The transpose carries ordinary and stable regular
orbital forms to their ambient counterparts. Restriction descends to
the stable quotient, and the transpose preserves geometric and stable
geometric distributions. The neutral stabilizers have common measure
factors as well.

For parabolic systems with matching chambers, Iwasawa factors, relative
heights and relative measures as in `ParabolicInclusion`, the same $P$
identifies the weighted integrands on the orbit quotients at matching
regular equisingular points. Integrability is equivalent and the two
raw $J$ values agree. The passage to invariant weighted integrals via
the lower terms and spectral maps is separate.
