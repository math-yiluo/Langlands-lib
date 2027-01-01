# Null homotopies and restricted coinvariants

`TestResolution.NullAt` is the homotopy identity in a single degree $n$
of an augmented chain resolution $E$ of pair modules. It asks for
$f=d_n s+b$ where $d_n:E_{n+1}\to E_n$, the map $s$ is a pair map,
and $b$ factors by a pair map through the outgoing differential
(or is zero in degree zero). It makes no simultaneous choice of
homotopies in different degrees.

For a chain endomorphism $f$ with $\epsilon f_0=0$ and projective terms,
`nullAt_of_aug` constructs this decomposition at every degree. At zero,
exactness at the augmentation and projectivity give a lift of $f_0$
through $d_0$. Given $d_n s=f_n-b$, one has $b d_n=0$ by exactness
and `preBoundary_d`. Hence $d_n(f_{n+1}-s d_n)=0$. Lift this difference
through $d_{n+1}$ to obtain the next decomposition.

`coinvariant_boundary_of_nullAt` restricts along a geometric pair map
and takes coinvariants for a stable ideal of the source pair. If the
projection of $x$ is a cycle, the projection of $b x$ vanishes because
the factor through the outgoing differential descends to coinvariants.
The projection of $s x$ thus bounds the projection of $f x$. This last
implication uses only the decomposition at the given degree.

These are internal consequences of the projective lifting property and
`StableIdeal.map_projection`. For the summand comparison in Vogan,
*Representations of Real Reductive Lie Groups* (1981), Theorem 6.6.15,
printed pp. 420–421, the intended use is to start with an ambient central
operator minus a scalar on the intermediate resolution and test its
action on nilradical homology after restriction to the parabolic pair.
