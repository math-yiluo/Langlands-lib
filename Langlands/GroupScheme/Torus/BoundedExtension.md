# Bounded sequences after extending a Laurent field

`Langlands.GroupScheme.CharacterAction.BoundedExtensionStatement` is an
auxiliary assertion for descending bounds on translates from a splitting
field. Let $F=K((t))$, $R=K[[t]]$ and let $L/F$ be finite, with the
compatible $R$-algebra structure. There exists a discrete valuation subring
$O$ of $L$ consisting of the elements integral over $R$. For this ring,

* a sequence $x$ in $L$ lies in `boundedSequences O` precisely when some
  nonzero $r\in R$ makes every $r x_i$ integral over $R$,
* applying an $F$-automorphism of $L$ preserves and reflects boundedness,
* a sequence in $F$ is bounded for the Laurent valuation if and only if its
  image in $L$ is bounded for $O$.

The formulation uses a common denominator so that no identification of
value groups or choice of ramification index is required. The underlying
valuation ring construction comes from the integral closure of a henselian
discrete valuation ring in a finite extension of its fraction field.
