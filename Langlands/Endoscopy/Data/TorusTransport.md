# Changing the torus used to express the endoscopic point

Let $K/F$ be a field extension. For commutative group schemes $T,U$ over
$F$, `torusDualMap F K f` takes a complex character of the geometric
cocharacters of $U$ to the corresponding character for $T$ by
precomposition with $X_*(f)$, for $f:T\to U$. Its value on $y$ is the
original character evaluated on $f_K\circ y$. This construction uses
cocharacters over $K$ and does not require a splitting assumption.

The map is continuous for the evaluation topologies, since each evaluation
after pullback is a single evaluation before pullback. It preserves
identities and reverses composition by the functor laws for base change.
`torusDualMap_action` expresses the equivariance furnished by
`cocharacterLattice.galoisRepresentation_postcompose`.

For $i:T\simeq U$ and a dual torus embedding $e$ expressed in the coordinates
of $U$, `DualTorusEmbedding.ofIso` precomposes $e$ by the dual map of
$i^{-1}$. The dual map of $i$ is its inverse change of coordinates. This
proves injectivity and shows that the image and centralizer condition are
preserved. The following formulas explain how to use the transported
embedding.

* `ofIso_sT` identifies its point above $s$ with the pullback of $s_U$ by
  $X_*(i)$, by uniqueness of the point above $s$.
* `ofIso_realizes` uses the same lift of a Weil element, by equivariance.
* `ofIso_killsCenter` reduces the central annihilation condition at $y$ to
  the condition at $X_*(i)y$.

These are functorial consequences of the construction of `DualTorusEmbedding.sT`.
They implement the coordinate change for the point in Langlands–Shelstad,
*On the definition of transfer factors*, §3.1, when the identification of
matching tori is given as an isomorphism over $F$. Admissibility of that
identification is a separate condition.
