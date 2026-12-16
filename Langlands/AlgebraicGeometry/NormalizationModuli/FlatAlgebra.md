# Flatness for bounded algebras

Work with commutative rings $A\to B\to C$ and suppose $C$ is bounded by $d$
with numerator ideal $I$ as in `NormalizationModuli.BoundedAlgebra`.
The following consequences are derived from the linear description $C\simeq I$
and standard flatness properties of short exact sequences.

* If $B$ and $B/I$ are flat over $A$, so is $I$, hence so is $C$.
* If $B/I$ and $B/(d)$ are flat over $A$, then $B/dI$ and $C/dC$ are flat over $A$.
  For $B/dI$ only regularity of $d$ on $B$ is needed in addition to the two flatness assumptions.

The proof constructs short exact sequences using `Submodule.mapQ`. For a linear
map $u:M\to B$ with image $L$ and an ideal $R\subseteq L$, the induced map from
$M/u^{-1}(R)$ to $B/R$ is injective with image the kernel of $B/R\to B/L$.
First take $u$ to be multiplication by $d$ on $B$ and $R=dI$. Regularity gives
$u^{-1}(R)=I$. The outer terms are flat, so `GenericFlatness.flat_of_exact`
gives flatness of $B/dI$. Next take $u$ to be the linear equivalence $C\simeq I$
followed by inclusion, with the same $R$. Now $u^{-1}(R)=dC$ by linearity and
bijectivity of the equivalence. This time the middle and right terms are flat.
`Module.Flat.ker_of_surjective_of_flat` gives flatness of the left term,
just as for $I$ in the first assertion.
