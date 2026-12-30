# Derived Whittaker functionals and compact translates

`DerivedWhittaker.compact_transfer` compares two smooth Whittaker functionals $\omega$ and $\eta$ for the same generic cell. Assume the restriction of $\eta$ to the smooth vectors is a finite linear combination of derivatives of $\omega$. There is a continuous linear endomorphism $D$ of those vectors such that for each $m$ in the zero Levi $M$ there is a $k$ in its maximal compact subgroup with
$$
 \eta(\sigma(m^{-1})x)=\omega(\sigma(m^{-1})\sigma(k)D\sigma(k^{-1})x)
$$
for every smooth vector $x$.

The proof first passes to the minimal parabolic of $M$ coming from the given minimal pair $B$. A positive root of $M$ lifts to a positive root of $B$ vanishing on the regular element of the ambient parabolic. If a simple root lifted to a sum of two positive roots, both summands would have to vanish there since they have the same weak sign by the standard face hypothesis for the opposite parabolic. Both would descend, contradicting simplicity.

For a nilradical direction $X$ in $M$, evaluate the character along the conjugated exponential. The continuous one-parameter character is $\exp(tz)$ for a complex $z$. Differentiating the Whittaker equation in the smooth vector topology gives $\omega\circ d\sigma(X)=z\omega$. The lift of a simple root has a direction with nontrivial character at time one, so $z\ne 0$ there. Continuity in the smooth vector topology follows from the factorization through finitely many word derivatives in `HilbertSmooth.exists_factor`.

Now `whittakerSplitDerivatives` supplies the single operator $D$ on inverse split translates. It is continuous since each word in the infinitesimal action is continuous. Factor $m=kan$ using the compactness of the zero Levi of a minimal parabolic. Both functionals transform by the same character under $n^{-1}$. Apply the split identity to $\sigma(k^{-1})x$ and insert $\sigma(k^{-1})\sigma(k)$ to get the displayed formula.
