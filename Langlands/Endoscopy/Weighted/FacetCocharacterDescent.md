# Descent of cocharacters by evaluation on units

Let $K/F$ be a field extension and let $G$ be a group scheme over $F$.
For a cocharacter $\chi$ of $G_K$, `CocharacterDescent.value` sends
$u\in K^\times$ to the corresponding $K$-point of $G$. It first evaluates
$\chi$ on the affine point with coordinate $u$, then applies the canonical
base change equivalence.

`value_eq` compares this evaluation with `affineCocharacterValue`, whose
input point lies over the identity test scheme. The comparison uses
naturality of the unit coordinate along the identity on spectra.
`value_baseChange` identifies the evaluation of a base-changed cocharacter
with its original evaluation on $K^\times$ via the multiplicative group
base change isomorphism.

For affine $G$ and infinite $K$, `ext_value` shows that the values on
$K^\times$ determine $\chi$, by the density criterion for morphisms out
of a split torus. If $K/F$ is Galois, `exists_of_equivariant` proves that
$\chi$ has the values of an $F$-cocharacter whenever
$\sigma(\chi(\sigma^{-1}u))=\chi(u)$ for all $\sigma$ and $u$. The transport
formula `affineCocharacterValue_transport` and `ext_value` give equality
of the transported morphisms. Applying transport to the identity character
of the multiplicative group compares the two source isomorphisms. The
resulting descent condition is precisely the one in
`Descent.GaloisHom.exists_hom`.

This is a derived descent lemma for realizing the parabolics in
Waldspurger, *Endoscopie et changement de caractéristique*, C, §§4.7 and
5.3. In the apartment application, Galois equivariance can be checked on
the character coordinates of a split geometric torus.
