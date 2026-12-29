# When local torus cocycles come from one global cocycle

Arthur, *A stable trace formula III*, §7, proof of Lemma 7.2,
p. 100, invokes Kottwitz, *Stable trace formula. Elliptic singular
terms* (1986), Theorem 2.2 and Corollary 2.5, to pass from a vanishing
character obstruction to global inner forms. `TorusTwistExactStatement`
is the torus case of the cohomological step. It applies in particular
to classes lifted to a torus before twisting. Passing from general
inner forms to such lifts is outside this assertion.

Let $T$ be a torus over a number field $F$. For all finite and real
places give classes $c_v$ and $r_w$ respectively in $H^1(F_v,T)$ and
$H^1(F_w,T)$, using locally constant cocycles. Require $c_v=1$ outside
a finite set $S$ of finite places. Complex places have trivial
cohomology in degree one and do not occur in the families.

`RealizesTorusTwist` asks for a locally constant cocycle of
$\Gamma_F$ in $T(\bar F)$ with these classes. To take a component, embed
its values diagonally in $T(\bar F\otimes_F\mathbb A_F)$, restrict
along the decomposition homomorphism and project to the local points.
The embeddings are those of `PlaceEmbeddings.standard`.

Write $\widehat T=\operatorname{Hom}(X_*(T_{\bar F}),\mathbb C^\times)$.
`finiteTwistPairing` and `realTwistPairing` use the isomorphisms from
`finite_family` and `real_family` in `TorusPlacePairing`. These send
a local class to a character of $\pi_0(\widehat T^{\Gamma_v})$ in the
global cocharacter coordinates. On the restriction of a globally fixed
point they have the `PairsAt` normalization, using the local torus
pairing at the finite places and the real sign pairing at the real
places. Denote the characters by $\chi_v(c_v)$ and $\chi_w(r_w)$.
The assertion is that realization is equivalent to
$$
\prod_{v\in S}\chi_v(c_v)([\kappa]_v)
\prod_{w\ \mathrm{real}}\chi_w(r_w)([\kappa]_w)=1
\qquad(\kappa\in\widehat T^{\Gamma_F}),
$$
where $[\kappa]_v$ is the local component of $\kappa$.

The criterion follows from adelic localization and global torus
Tate–Nakayama duality. The product computes the character of the
adelic class reduced modulo diagonal points. Triviality of that class
allows an adelic coboundary adjustment to make the cocycle diagonal.
