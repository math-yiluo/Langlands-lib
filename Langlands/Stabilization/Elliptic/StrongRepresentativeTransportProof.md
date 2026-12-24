# Preservation of strong regularity and ellipticity

`strongRepresentativeTransport` proves `StrongRepresentativeTransportStatement`.
This is the transport of representatives underlying the stable classes in
Kottwitz (1986), Lemma 9.7.

Let $e:H\simeq G$ restrict to $f:T_a\simeq T_b$. The commutative inclusion
square remains a torus factorization after base change to an algebraic closure.
In `sc_map`, postcomposition by `Choice.geometricPreimageMap` induces an
integral linear map $p$ on cocharacters of the preimage tori in the simply
connected covers. By `Choice.geometricPreimageMap_comp`, composing $p$ with
`b.corootMap` gives `a.corootMap` followed by postcomposition with the
geometric base change of $f$.

Use the inverse square to obtain $q$ in the other direction. After application
of `b.corootMap`, the composite $pq$ is the identity by cancellation of $f$
with its inverse. Injectivity of `b.corootMap` gives $pq=1$. The same
injectivity proves Galois equivariance of $p$, using `Choice.corootMap_galois`
and `cocharacter_galois_comp` for the rational morphism $f$. Any invariant
integral linear functional on the target preimage lattice therefore pulls
back to an invariant one on the source, which vanishes by ellipticity.
Surjectivity of $p$ gives vanishing on the target.

The inclusion square also identifies the image of the point under $e$ with
the image of the transported torus point in $G$. The isomorphism $e$ takes
the representing map of its point centralizer to the composite with $e$ by
`isRepresentedBy_pointCentralizer_comp_iso`. Precomposing with the inverse
of the torus isomorphism gives precisely the chosen target inclusion.
