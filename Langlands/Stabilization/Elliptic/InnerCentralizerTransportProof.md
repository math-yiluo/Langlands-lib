# Transport of a strongly regular elliptic centralizer

[`innerCentralizerTransport`](InnerCentralizerTransportProof.lean) proves
[`InnerCentralizerTransportStatement`](InnerCentralizerTransport.md). Let $F$ be a
number field, $K=\bar F$, and $\psi:J_K\to G_K$ the given inner identification
of connected reductive groups. Write $j_A:A\to J$ for the torus of the given
representative, $t_A\in A(F)$ for its distinguished point, and
$y=j_A(t_A)$. Reverse the given conjugacy to choose $g\in G(K)$ with
$g\psi(y)g^{-1}=x$ for the prescribed $x\in G(F)$.

The comparison of centralizers after (9.6.1) in Kottwitz, *Stable trace
formula: elliptic singular terms*, Math. Ann. **275** (1986), §9.6, p. 394,
identifies the connected centralizers up to inner twist. Here strong
regularity makes the full centralizer of $y$ a torus. The proof constructs
the full centralizer of $x$, descends the torus isomorphism and transfers
ellipticity using the simply connected covers in the two choices.

## The rational centralizer and its point

Let $j_B:B\to G$ represent the closed point centralizer of $x$.
In `InnerCentralizer.conjugate`, the base change of $j_A$ represents the
centralizer of $y$ over $K$. Postcomposition first with $\psi$ and then
with $\operatorname{Int}(g)$ makes it represent the centralizer of $x$
over $K$. The lemma `comparePoints` identifies evaluation of the base change
isomorphism with evaluation of the given local isomorphism, so the hypothesis
on $g$ gives the required equality of sections.

The base change of $j_B$ represents the same subgroup functor. Uniqueness of
representatives gives an isomorphism $A_K\simeq B_K$ compatible with these
inclusions. Thus $B_K$ is a torus and its inclusion is maximal, since
$A_K$ is maximal and both ambient maps are isomorphisms.
`InnerCentralizer.choice` descends these two properties to $F$, keeping
the derived group and simply connected cover of the supplied `Choice F G`.
Since $x$ centralizes itself, it lifts to $t_B\in B(F)$ with $j_B(t_B)=x$.

## Descent with the chosen conjugating element

Apply [`InnerTorusTransport.exists_torusIso`](InnerTorusTransport.md) to the two
centralizer inclusions, using [`GeometricTwist.isInnerGeometric`](../Singular/GeometricTwistProof.md).
For $\sigma\in\operatorname{Gal}(K/F)$ write
${}^{\sigma}\psi=\operatorname{Int}(u_\sigma)\circ\psi$. Then
$\sigma(g)u_\sigma g^{-1}$ centralizes $x$ by rationality of $x$ and $y$.
It therefore belongs to $j_B(B(K))$ and acts trivially there by conjugation.
The resulting isomorphism $i:A\simeq B$ over $F$ carries $t_A$ to $t_B$
and satisfies

$$j_B(i(z))=g\psi(j_A(z))g^{-1}\qquad(z\in A(K)).$$

In `InnerCentralizer.matchesTori`, this identity implies equality of the
corresponding morphisms over $K$ by `GeometricTwist.hom_ext_cover`.
Indeed $A_K$ is smooth, hence reduced and locally of finite type, and $G_K$
is separated. This gives the condition `Singular.MatchesTori` used below.

## Ellipticity on the cocharacter lattices

Let $L_A$ and $L_B$ be the cocharacter lattices of the preimages of $A$ and
$B$ in the simply connected covers of the derived groups. Write $c_A$ and
$c_B$ for their injective `corootMap`s to $X_*(A_K)$ and $X_*(B_K)$.
By [`MatchesTori.mem_corootImage`](../Singular/InnerFundamentalProof.md),
$i_*c_A(\nu)$ lies in the image of $c_B$ for each $\nu\in L_A$.
`InnerCentralizer.scMap` chooses a lift $p(\nu)$ with
$c_B(p(\nu))=i_*c_A(\nu)$. Injectivity of $c_B$ makes $p$ additive and
hence $\mathbb Z$-linear. Applying the same construction to the inverse
matching gives $q:L_B\to L_A$ with $p(q(w))=w$, again by injectivity of $c_B$.

The map $p$ commutes with Galois action because $i$ is defined over $F$ and
both coroot maps commute with that action. For any invariant integral linear
form $\ell$ on $L_B$, the composite $\ell\circ p$ vanishes by
[`IsEllipticTorus`](KottwitzGroup.md) for $A$. Evaluating at $q(w)$ gives
$\ell(w)=0$, proving ellipticity for $B$. The resulting `StrongRepresentative`
has element $x$ by the equation for $t_B$. The point and geometric identities
for $i$ use the same $g$ chosen at the start.
