# Descent of group isomorphisms on framed affine tests

The description of a twisted centralizer in a local frame leads to a
descent problem. See Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), Lemma 2.4.4 and Proposition 2.4.7,
pp. 35–37. `EtaleRightTorsor.framedGroupIso` is a general auxiliary
result for this step, derived from the étale sheaf property of
representable functors.

Let $\rho$ be an étale right torsor on $S$ for a discrete group $D$.
For group schemes $M,N$ over a scheme $C$ over $S$, suppose that each
affine $T$ over $S$ with a frame $s$ of $\rho$ and a map $c:T\to C$
over $S$ gives a group isomorphism $M_c(T)\simeq N_c(T)$. Here the
subscript means that points are taken over the specified map to $C$.
If these isomorphisms commute with restriction and are invariant under
changing $s$ by each constant element of $D$, a unique isomorphism
$M\simeq N$ over $C$ induces them.

First work over a single base. Arrows with affine source admitting a
frame form a covering presieve, since a trivializing étale cover can
be refined by affine opens. Separatedness gives `framedAffine_ext`.
To glue the proposed maps, choose a frame on each such source. Two
frames pulled back to an arbitrary common test differ by a locally
constant function to $D$. Each point of the test has an affine open
neighborhood inside a fiber of that function. On this open the
restriction law and constant change of frame give equality. This proves
compatibility on the whole test. The sheaf property supplies the map,
and the same compatibility argument shows it has the prescribed value
in every frame.

Apply this construction also to the inverse pointwise isomorphisms.
Testing on framed affines proves the two inverse identities and proves
multiplicativity after restriction from arbitrary tests. The criterion
`Semidirect.isMonHom_of_mul_comp` then gives a morphism of group objects.
Testing the forward map on framed affines proves uniqueness.

Finally pull $\rho$ back along $C\to S$ and use the structure map of
each test over $C$ as its parameter. For the formula at an arbitrary
$(T,s,c)$, transport $s$ along the canonical isomorphism over $S$
between $T$ and the test obtained by composing $c$ with $C\to S$.
Its underlying scheme map is the identity, so naturality gives the
required pointwise formula.
