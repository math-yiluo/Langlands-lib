# Temperedness of unitary limits with nondegenerate parameters

The theorem `connectedNondegenerateLimitTempered` proves
`ConnectedNondegenerateLimitTemperedStatement` using the irreducibility and
coefficient bounds associated with Knapp, *Representation Theory of Semisimple Groups*
(1986), Theorem 12.26(a),(b), p. 460, and Corollary 12.27, p. 461. The coefficient criterion
is Theorem 8.53(a), p. 260, here formulated on the norm-one group.

Let $\delta$ be a unitary limit with nondegenerate data on a connected group.
`connectedNondegenerateLimitIrreducible` gives irreducibility of its Harish-Chandra
module. The limit is admissible by `isAdmissibleLC_of_isLimitOfDiscreteSeries`, so
`isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule` gives topological irreducibility of
$\delta$. Thus `connectedIrreducibleLimitCoefficients` applies to this same representation
and to the given Haar measure $\mu$ on the norm-one group.

Unitarity restricts to the norm-one group. For two $K$-finite vectors $x,y$, take the
continuous linear functional $z \mapsto \langle x,z\rangle$ and the vector $y$. Their coefficient
$g \mapsto \langle x,\delta(g)y\rangle$ is $K$-bifinite by `isKBifiniteFunction_coefficient`.
Its restriction to the norm-one group therefore lies in $L^p(\mu)$ for every real $p>2$.
Together with restricted unitarity, this gives `IsTempered R δ μ`.
