# Proof of the integrability of the intermediate weights at a fixed shift

`Langlands.Endoscopy.Weighted.Unramified.unitIntegrability` proves
[`UnitIntegrabilityStatement`](UnitIntegrability.md), the convergence criterion
for the intermediate integrals of [`UnitDeformation`](UnitDeformation.md) used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, pp. 185–186 and II.1.5, pp. 194–196. It is the conjunction of
`leviFiberIntegrability`, proving `LeviFiberIntegrabilityStatement`, and
`shiftedUnitIntegrability`, proving `ShiftedUnitIntegrabilityStatement`. The
proof follows the argument sketched on the page of the statement. Its main
input is `outerQuotient`, the proof of `OuterQuotientStatement` in
[`OuterQuotientProof`](OuterQuotientProof.md).

## A single weight

Let $\varphi(Zg)=f(g^{-1}pg)\,\omega(g)\,v(g)$ be the integrand
`twistedIntegrand B p Z hp ω hω f v hv` on $Z\backslash G$.

*Local constancy.* `continuous_of_rightInvariant_openSubgroup` shows that a
function $\psi$ on $G$ with $\psi(gk)=\psi(g)$ for all $k$ in an open subgroup
$K$ is continuous. The set $\{x : g^{-1}x\in K\}=gK$ is a neighbourhood of $g$
on which $\psi$ is constant. For $k\in K$ one has
$(gk)^{-1}p(gk)=k^{-1}(g^{-1}pg)k$, so the conjugation invariance of $f$, the
triviality of $\omega$ on $K$ and the right $K$-invariance of $v$ give
$\psi(gk)=\psi(g)$ for $\psi(g)=f(g^{-1}pg)\omega(g)v(g)$. The right invariance
of $v$ is the hypothesis $v(mgk)=v(g)$ at $m=1$.
`continuous_twistedIntegrand_of_level` then obtains continuity of $\varphi$
because $G\to Z\backslash G$ is a quotient map
(`leftQuotient_isOpenQuotientMap`). A continuous complex function on the Borel
space $Z\backslash G$ is strongly measurable (`Continuous.stronglyMeasurable`),
which is the first half of the conclusion.

*Integrability.* `outerQuotient`, applied to the outer orbit measure $O$ on
$H\backslash G$, the compact open level $K$ and the compact set $T$ of the
hypothesis, gives a finite set $T'\subset G$. For the data
$j:M\simeq H$, the inner orbit measures and `OuterMeasures`, $\varphi$ is
integrable as soon as every fiber `outerFiber j φ g` with $g\in T'$ is
integrable on $A\backslash M$. Its three hypotheses hold:

- $\varphi$ is strongly measurable, as above;
- its support lies over $T$: if $\varphi(Zg)\neq 0$ then $f(g^{-1}pg)\neq0$,
  so $Hg\in T$, and the projection of $Zg$ to $H\backslash G$ is $Hg$;
- $\varphi$ is invariant under right translation by $K$, by the computation
  above.

The fiber over $g$ is
$Aq\mapsto\varphi\bigl(Z\,j(m)g\bigr)$ with $m$ the chosen representative of
$Aq$. The hypothesis on $v$, applied to the element $j(m)$ of $H$ and to
$k=1$, gives $v(j(m)g)=v(g)$, and $\omega(j(m)g)=\omega(j(m))\omega(g)$.
Hence the fiber is
$$
  Aq\longmapsto f\bigl((j(m)g)^{-1}p\,(j(m)g)\bigr)\,\omega(j(m))\cdot
  \bigl(\omega(g)v(g)\bigr),
$$
the integrable function of the hypothesis times a constant, so it is
integrable (`Integrable.mul_const`).

## Auxiliary facts on twisted spaces

For a twisted space $X$ of $G$:

- `twistedSpace_conj_one`: conjugation by $1$ is the identity.
- `conj_mem_twistedUnit_coset` and `twistedUnit_test_conj`: let
  $\widetilde K=\{k\cdot o : k\in K\}$ be the twisted coset of a twisted unit,
  with origin $o$. The condition `normalizes` says
  $\widetilde K=\{o\cdot k : k\in K\}$. For $k\in K$ and $x=a\cdot o$ with
  $a\in K$, write $o\cdot k=b\cdot o$ with $b\in K$. Then
  $k^{-1}xk=(k^{-1}a)\cdot(o\cdot k)=(k^{-1}ab)\cdot o\in\widetilde K$. Applying
  this to $k^{-1}$ gives the converse, so the indicator `U.test B` of
  $\widetilde K$ is invariant under conjugation by $K$.
- If both actions are continuous (`IsTopological`), conjugation by $g$
  and left translation by $g$ are continuous with continuous inverses
  (conjugation and translation by $g^{-1}$). They are homeomorphisms, in
  particular closed embeddings (`twistedSpace_isClosedEmbedding_conj`,
  `twistedSpace_isClosedEmbedding_left`).
- `isCompact_twistedUnit_coset`, `isOpen_twistedUnit_coset`: $\widetilde K$ is
  the image of the compact open subgroup $K$ under the continuous open map
  $k\mapsto k\cdot o$, hence compact and open. In a Hausdorff space it is also
  closed, so its indicator is locally constant
  (`isLocallyConstant_indicator_one_of_isClopen`,
  `isLocallyConstant_twistedUnit_test`).

For a twisted space $Y$ of $M$ and a map $\iota:Y\to X$ with
$\iota(m\cdot x)=j(m)\cdot\iota(x)$ and $\iota(x\cdot m)=\iota(x)\cdot j(m)$:

- `isClosedEmbedding_of_left_intertwines`: fix $y\in Y$. Every point of $Y$ is
  $m\cdot y$ for a unique $m$, and $\iota(m\cdot y)=j(m)\cdot\iota(y)$. Thus
  $\iota$ is the composite of the inverse left chart of $Y$ at $y$, the
  isomorphism $j:M\simeq H$, the inclusion $H\subset G$ and the left chart of
  $X$ at $\iota(y)$ (`chartHomeomorph`). The charts and $j$ are homeomorphisms
  and the inclusion of the closed subgroup $H$ is a closed embedding, so
  $\iota$ is a closed embedding. This only uses the left intertwining.
- `twistedSpace_conj_of_intertwines`: since $j(m)^{-1}=j(m^{-1})$,
  $$
    j(m)^{-1}\iota(x)\,j(m)=\iota(m^{-1}x)\,j(m)=\iota(m^{-1}xm).
  $$
- `twistedSpace_conj_left_of_mem_center`: for $c$ central in $M$,
  $m^{-1}(cx)m=(m^{-1}c)\cdot x\cdot m=c\cdot(m^{-1}xm)$, using
  $m^{-1}c=cm^{-1}$ and the commutation of the two actions.

## The intermediate integrals

In `shiftedUnitIntegrability` the eventual hypothesis on shifts is pulled back
by `filter_upwards`. Fix a shift $h$ in the resulting neighbourhood, with
$p(h)=\iota(z(h)\cdot y)$ and a compact set $T\subset H\backslash G$ bounding the
support of $g\mapsto 1_{\widetilde K}(g^{-1}p(h)g)$. Fix an intermediate Levi
space $J$. Then `D.IntegrableAt h` at $J$ is the integrability conclusion of
`leviFiberIntegrability` with

- the point $p(h)$, the subgroup $Z$, the character $P.\omega$;
- the test `U.test B` and the projected weight
  $v(x)=$ `twistedWeight D.Φ J (D.T J x)`, left $Z$-invariant by
  `D.invariant J`;
- the level $K$ of the twisted unit as an open subgroup, compact by
  `U.isCompact`, with $P.\omega$ trivial on it by `D.unramified` and the test
  invariant under conjugation by `twistedUnit_test_conj`;
- the left $H$ and right $K$ invariance of $v$ from the hypothesis on the
  projected weights, and the compact set $T$.

It remains to check the fiber integrability. Fix $g\in G$ and put
$\Psi(x)=g^{-1}\,\iota(z(h)\cdot x)\,g$ on $Y$. This is the composite of left
translation by $z(h)$, $\iota$ and conjugation by $g$, all closed embeddings,
so $\Psi$ is a continuous closed embedding. The function
$x\mapsto 1_{\widetilde K}(\Psi(x))$ is locally constant, as the composite of
a locally constant function with a continuous map
(`IsLocallyConstant.comp_continuous`). It vanishes off
$\Psi^{-1}(\widetilde K)$, which is compact because $\Psi$ is a closed
embedding and $\widetilde K$ is compact. It is therefore a Schwartz–Bruhat
function on $Y$. For $m\in M$ the two identities above give
$$
  (j(m)g)^{-1}p(h)\,(j(m)g)
  =g^{-1}\iota\bigl(m^{-1}(z(h)\cdot y)m\bigr)g
  =g^{-1}\iota\bigl(z(h)\cdot(m^{-1}ym)\bigr)g=\Psi(m^{-1}ym).
$$
Hence the fiber integrand
$Aq\mapsto 1_{\widetilde K}\bigl((j(m)g)^{-1}p(h)(j(m)g)\bigr)\,P.\omega(j(m))$
is the integrand of the orbital integral at $y$ of this Schwartz–Bruhat
function, integrable by hypothesis. The second component of
`leviFiberIntegrability` is the integrability required by
`UnitDeformation.IntegrableAt`.
