# Common regular detection and finite interpolation

`twistedDetection` proves [TwistedDetectionStatement](TwistedDetection.md)
assuming the dimension and support statements. Call a regular Levi index
*common regular* if its image in the ambient space is also regular.

## Localizing separation

Suppose a compact orbital class vanishes at the common regular indices
above an open set. Fix any regular Levi index above this set. Choose a
clopen neighbourhood of its parameter inside the open set. In
`detect_open`, project the test class by the indicator of this smaller
neighbourhood. Its common regular values vanish inside by hypothesis and
outside by the cutoff. By `leviSeparation` a representative belongs to
the orbital kernel, so the projected class is zero. At the chosen index
the projection leaves the evaluation unchanged.

For detection near an arbitrary parameter set, take an open neighbourhood
witnessing the assumed vanishing on common regular indices. The preceding
argument gives vanishing on all regular Levi indices there, as required
for membership in the local vanishing subspace.

## One finite family for the entire fibre

Fix a parameter $y$, a regular neighbourhood $W$ and a set $S$ in the
filter `nearClasses` at $y$. The ordinary Shalika laws give a parameter
neighbourhood $V$ of $y$ such that $S$ contains the subspace of
distributions supported over $V$. Write $U=W\cap p^{-1}(V)$ for the
shrunk regular neighbourhood and $g$ for the ordinary Shalika projection.
Its range lies in the annihilator $R$ of the local vanishing subspace.
By detection and the lifting part of `ordinaryShalikaLaws`, every element
of $R$ is the projection of a combination of common regular evaluations
from $U$. Thus the projected evaluations span $R$.

The local test quotient is finite dimensional by `TwistedDimensionStatement`.
Its dual is isomorphic to $R$. The lemma `finite_selection` extracts an
independent subfamily spanning $R$ and takes the image $P$ of its indices
in the original index set. Injectivity preserves the cardinality, so
$|P|$ equals the dimension of the local quotient, including when this
dimension is zero.

For each $i\in P$, evaluation at $i$ kills every test vanishing near
$p(i)$. Thus `span_supported` puts the entire span before projection in
the subspace supported over $V$, hence in $S$. The ordinary Shalika laws
and `TwistedSupportStatement` identify the projected span $R$ with
`sourceOver` for the semisimple fibre of $y$, including the allowed
commuting unipotent parts.
