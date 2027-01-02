# Simultaneous conjugacy in the covered triangle

`LeviTriangleChangeStatement` compares the three maps of Lemma 6.4.3 of
T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), pp. 1283–1284. This is a derived comparison
in the coordinates of the proof. It uses the gauge transitions of §3.3
(pp. 1242–1243), the canonical torus embedding (4.1.1) and its change of
choices in §4.1, the signed reduction of Proposition 5.5.1 and the
compatible gauges of Lemma 6.2.1. All groups below are in the form
pulled back to the chosen parameter group $W$.

## Inputs

Fix a connected reductive group $M$ and a maximal torus $S$ split by a
finite Galois extension $K/F$ in characteristic zero. Write $A$ for the
root datum of the cover for $R(S,M)$. Use a partition of a full signed
datum $D$ into $A$ and $C$, a torus map $a:S\to T$ and a signed reduction
$\pi:C\to Q$ over $a$. In `LeviTrianglesStatement`, $C$ is the complement,
$T=M_{\rm ab}$, $Q$ is the Weyl orbit datum and $D$ uses $R(S,G)$. The
comparison works for any such partition and signed sum law. Take two
triples of gauges $(p,d,c)$ and $(p',d',c')$ with $d$ restricting to $p$
and $\pi^*c$, and likewise for the primed gauges. The Tits systems $U,V,B$
are fixed for $A,D,Q$, respectively.

Use a reduced split pairing for $S$ in $M$, two bases and pinned
realizations in a common ordinary matrix L-group $L$ satisfying
`RelatedPinnings`. The parameter projection $q:W\to\mathrm{Gal}(K/F)$
is a continuous surjective homomorphism of topological groups. The
ordinary extension $X$ has kernel inclusion $X.\mathrm{inl}$ given by
`L.includeDual`. The two `DualExtension` structures $Y,Y'$ have a common
identification $Z$ of the analytic dual of the coefficient lattice with
the centre of $\widehat M=L.\mathrm{dual}$. Their splittings $s,s'$ may
differ. The lattice map $f$ to the cocharacters of $T$ satisfies
$Z f^*=i\widehat a$ for the given map $i:\widehat S\to\widehat M$.
Here $f^*$ is `analyticPull f` and $\widehat a$ is the dual torus map.

The input maps $u_M,u'_M$ are canonical internal torus embeddings for
the respective realizations and gauges. The maps $\alpha,\alpha'$ from
the full torus forms to the covered Levi forms have those internal
formulas on underlying spaces (`IsTorusLeviEmbedding`). The restriction
of $\alpha$ at $w=1$ is $i$ in kernel coordinates. This last identification
is the dual restriction in `LeviFactorizationStatement`.

## Transitions and conjugators

Write $c_W(w)=f^*(s^Q_{c/c'}(q(w)))$, with $s^Q$ the gauge-change cochain.
The Levi twists are $t=f^*B_c$ and $t'=f^*B_{c'}$. There are continuous
group isomorphisms between the two full torus forms and the two Levi
forms, respectively. In underlying coordinates they are
\[
 \tau(z,w)=(z\,s^D_{d/d'}(q(w)),w),\qquad
 E(y)=X.\mathrm{inl}(Z(c_W(w)))\,y\quad(y\text{ over }w).
\]
The Levi transition preserves projection and is the identity on the kernel.
There is a single $m\in\widehat M$ such that
$\alpha'\tau=\operatorname{Ad}(m)E\alpha$, using the kernel inclusion in
the new twist. The unique continuous splitting correction $k$ satisfies
$s(w)=X.\mathrm{inl}(k(w))s'(w)$.

For the relative maps use a common target extension $O$ with kernel $H$.
Write $[b]=O.\mathrm{inl}(b)$. Assume embeddings $\eta,\eta'$ satisfying
`IsLeviEmbedding` for dual maps $h,h'$ and sections $n,n'$. The relative
pinning comparison is input on the dual group and on the sections. For
$g\in H$ assume
\[
 h'=\operatorname{Ad}(g)h,\qquad
 [h'(Z(c_W(w))k(w))]n'(w)=[g]n(w)[g]^{-1}.
\]
Then
\[
 \eta'E=\operatorname{Ad}([g])\eta,\qquad
 \eta'\alpha'\tau=\operatorname{Ad}([g h(m)])\eta\alpha .
\]
The factor $k(w)$ expresses the old splitting in the new coordinates.
It is $1$ for unchanged splitting. The assertion supplies the internal
conjugator and transports the given relative comparison to the entire
triangle. Constructing a relative conjugator for a given pair of geometric
pinnings is a separate problem.
