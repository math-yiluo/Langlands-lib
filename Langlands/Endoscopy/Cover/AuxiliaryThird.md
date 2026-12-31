# The inverse image torus and the correction to the third factor

`AuxiliaryThirdStatement` isolates the change of the torus character in the proof of Kaletha, arXiv:2209.14357v2, Proposition 4.5.1, p. 67. In the notation of that proof, the comparison of embeddings defining the third factor takes place on $S_1$, the inverse image of $S$ in $H_1$. In splitting coordinates the change is given by a central cocycle on the auxiliary group. This statement treats an arbitrary cocycle downstairs and an arbitrary central correction admitting a torus presentation.

Let $Z$ give the extension $H_1\to H$, and let $j:T\to H$ be a maximal torus. There is a maximal torus $k:U\to H_1$ whose subgroup functor equals the preimage of the range of $j$, with a projection $r:U\to T$ making the square commute. For $b\in H_1(F)$ over $j(t)$ there is a unique $y\in U(F)$ with $k(y)=b$ and $r(y)=t$. The statement converts from rational points to coefficient points by `rationalCoeffEquiv`.

For a Weil cocycle $a$ in $\widehat T$ and a central cocycle $z$ of $H_1$ paired with $\nu$ by `CentralPairing.ViaTorus`, `auxiliaryCocycle` is
$$
 c(w)=\widehat r(a(w))\,\widehat k(z(w)).
$$
Here $\widehat k$ on the centre means restriction via $X_*(U)\to\pi_1(U)\to\pi_1(H_1)$ over the separable closure. The statement gives the cocycle equation for $c$ and, for every $y$,
$$
 \langle c,y\rangle_U=\langle a,r(y)\rangle_T\,\nu(k(y)).
$$
The pairing family satisfies `Toral.IsTorusCorrespondence` and takes arguments in the abelianization of coefficient points. The sign uses the convention of `ZPairCharacterStatement`, where the image of the ordinary splitting is the inverse of the correction times the reference section. The identification of $a$ with a particular Langlands–Shelstad comparison of embeddings is a separate application.
