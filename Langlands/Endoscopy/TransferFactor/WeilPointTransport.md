# Transport of endoscopic points and of the dual torus

Langlands and Shelstad, *On the definition of transfer factors* (1987),
§1.2, pp. 5–6, give a group isomorphism $\alpha:H\to J$ over $F$ and an
L-isomorphism in the opposite direction in their definition of equivalence.
Conditions (i) and (ii) relate the two isomorphisms by duality and conjugation.
The comparison of transfer factors at the end of §4.4 then involves points
$h$ and $\alpha(h)$.

`Weil.IsPointTransport` specifies the compatibility needed **on tori**
when using [admissible embeddings](EndoscopicGroup.md). Write $S_H,S_J,S_G$
for the tori of the given splittings over $K$, with inclusions $i_H,i_J,i_G$.
The predicate requires an isomorphism $\rho:S_H\to S_J$ over $K$ and an element
$k\in H(K)$ such that

$$
\alpha^{-1}(i_J(\rho(t)))=k i_H(t) k^{-1}\qquad(t\in S_H(K)).
$$

The cocharacter maps $\ell,m$ into $X_*(S_G)$ must satisfy
$m\circ\rho_*=\ell$. Thus an embedding specified with $m$ can be read
using $\ell$ after pulling back the endoscopic torus. For a point $u$ of
the dual torus of $S_J$, viewed as a homomorphism on cocharacters, the
remaining condition reads

$$
j_J(u)=x j_H(u\circ\rho_*) x^{-1}.
$$

Indeed, in the image-subgroup presentation condition (ii) identifies the
L-isomorphism from the target to the source with conjugation by $x^{-1}$.
On the displayed tori the contravariant dual map in condition (i) sends
$u$ to $u\circ\rho_*$. The formula fixes the direction of transport even
when $H=J$ and $\alpha$ is an automorphism.

These are comparison conditions on chosen presentations. The predicate
alone imposes no based root datum condition, gives no assertion of existence
of the choices, and does not test equivalence of the endoscopic data or
condition (iii) on the endoscopic elements. Such hypotheses can be imposed
separately. There is no absolute normalization involved in this definition.
