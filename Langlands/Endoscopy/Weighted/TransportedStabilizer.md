# The centralizer at a rational endpoint

For the local count comparison in Halleck-Dubé, Lemma 16.20, pp. 158–159,
we need a common parametrization of translations for rational orbits in the
same geometric orbit. Let $L$ be the maximal unramified extension. Suppose
$d\in G(L)$ is an `IntegralTransport` taking a rational endpoint $x$ to the
distinguished point $y$. Let $j:T\to G$ and $i:S\to G$ represent the
centralizers of $y$ and $x$ by affine commutative groups.

`IntegralTransport.exists_stabilizerIso` gives an isomorphism $a:T\to S$
over $F$ satisfying

$$i_L\circ a_L=\operatorname{Ad}(d^{-1})\circ j_L.$$

Indeed, conjugating $j_L$ by $d^{-1}$ gives another representation of the
centralizer of $x$, hence an isomorphism over $L$. Each defect
$d\sigma(d)^{-1}$ fixes $y$ and so lies in $j_L(T(L))$. Conjugation by
that defect fixes $j_L$ as a morphism by commutativity on every test
scheme. Thus the conjugated inclusion is Galois invariant. Monicity of the
inclusion $i_L$ gives invariance of the isomorphism, which descends by
`Descent.GaloisHom.iso`. Only the action identity of the transporter is
needed in this descent.

For the Levi, `StabilizerTorus.transported` uses $i\circ a$ as the embedding
at the endpoint. By `transported_translations`, extending and conjugating
its valuation translations by $d$ gives exactly the image of the original
valuation section of $T$ under $j_L$. This retains the same translation
parameters for the two embeddings.
