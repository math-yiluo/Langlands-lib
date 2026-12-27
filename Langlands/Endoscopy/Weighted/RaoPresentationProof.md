# Proof of the common unipotent chart for the test and the height comparison

`raoPresentation` proves [RaoPresentationStatement](RaoPresentation.md), the
reduction for Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5. The notation follows that page. For $g\in G$ and a
point $p$ of the twisted space, $g^{-1}pg$ is `B.conj g p`, and $i(g)=d\,j(g)$.

The module first proves the reduction
`raoPresentation_of_chart_quotient`, which derives the statement from
[RaoChartStatement](RaoChart.md) and
[RaoQuotientStatement](RaoQuotient.md) taken as hypotheses (the latter with its
last universe equal to the universe of the field). Then `raoPresentation`
applies it to the theorems `raoChartStatement` of the module
`Langlands.Endoscopy.Weighted.RaoChartProof` and `raoQuotient` of the module
`Langlands.Endoscopy.Weighted.RaoQuotientProof`. Everything else is in the
namespace `RaoModel` and works with a fixed model `Z : RaoModel U P V`.

## Elementary facts on the model

- `isLocallyConstant_character`: $g\mapsto\omega(g)\in\mathbb C$ is locally
  constant, as the composition of the locally constant character with
  `Units.val`.
- `rightHomeomorph`: $g\mapsto d\,g$ is a homeomorphism $G\to X$. It is the
  bijective right chart at the origin, which is continuous and open by the
  axioms of the ambient twisted space.
- `isClosedEmbedding_i`: $i$ is a closed embedding, as the composition of
  this homeomorphism with the closed embedding $j$.
- `i_mul`: $i(gh)=i(g)\,j(h)$.
- `i_conj`: $i(n^{-1}gn)=j(n)^{-1}i(g)\,j(n)$. This uses that $d$ commutes
  with $j(G_0)$.

## Regularity

`regular` proves `Z.Regular` for $\kappa(x)=\omega(m(x))$ and
$h(y,g)=f(k(y)^{-1}i(g)k(y))\,\omega(k(y))$.

- Measurability of $\kappa$ (`measurable_coeff`). The function
  $g\mapsto\omega(i_M(g))$ on $M$ is invariant under left multiplication by
  $A$, because $i_M(a)$ lies in $H$ and $\omega$ is trivial on $H$. So it
  descends to a function on $A\backslash M$, which is continuous because the
  quotient map is a quotient map. The map $x\mapsto A\,r(x)$ is measurable: it
  is the measurable Levi quotient map of `LeviAverage` evaluated at the
  identity of the compact Levi subgroup $L$. Then $\kappa$ is the composition.
- Boundedness: $|\kappa(x)|\le 1$ since $\omega$ is unitary.
- Local constancy of $h$: the map
  $(y,g)\mapsto k(y)^{-1}i(g)k(y)$ is continuous ($k$ is continuous, $i$ is
  continuous and conjugation is jointly continuous), $f$ is locally constant,
  and so is $\omega$.
- Compact support of $h$. The set
  $C=\{\,c\,p\,c^{-1} : c\in K,\ p\in\operatorname{tsupport} f\,\}$ is compact as a
  continuous image of $K\times\operatorname{tsupport} f$, hence closed in the
  Hausdorff space $X$. Since $k(y)\in K$, if $h(y,g)\neq 0$ then
  $i(g)\in C$. So the support of $h$ lies in $\text{(parameter space)}\times
  i^{-1}(C)$. The parameter space is compact, and $i^{-1}(C)$ is compact
  because $i$ is a closed embedding.

## Compact bounds on the orbit

`orbitPoint` is the map $A\,g\mapsto i_M(g)^{-1}p_0\,i_M(g)$ on
$A\backslash M$. It is well defined because $i_M(A)\subseteq H$ fixes $p_0$,
and it is continuous (`continuous_orbitPoint`). `marginalPoint` is the
continuous map (`continuous_marginalPoint`)
$$ (A g,\ l,\ u)\ \mapsto\ i_M(l)\,\bigl(i_M(g)^{-1}p_0\,i_M(g)\bigr)\,i_M(l)^{-1}
   \cdot i_M(l)\,u\,i_M(l)^{-1} $$
on $(A\backslash M)\times M\times U_P$. Working with this map on the quotient
avoids lifting compact subsets of $A\backslash M$ to $M$.

`exists_bounds`: for compact $L_1\subseteq A\backslash M$ and
$L_2\subseteq U_P$ there are compact sets $T_0$ of parameters and $L_0$ of
radical elements such that, whenever the orbit equation
$m(x)^{-1}p_0\,m(x)=i(\xi(x))$ holds and `LeviAverage.marginal` maps $(y,x,n)$
into $L_1\times L_2$, we have $x\in T_0$ and $n\in L_0$.

Proof. Let $C_2$ be the image of $L_1\times L\times L_2$ under
`marginalPoint`, a compact set. Let $K_0$ be the set of pairs $(x,n)$ with
$i(\xi(x)\,n)\in C_2$. It is compact: $i$ is a closed embedding and
$(x,n)\mapsto\xi(x)n$ is the closed embedding of `RaoData`. Take
$T_0,L_0$ to be the two projections of $K_0$. If the marginal of $(y,x,n)$ is
$(A\,r(x)l(y),\ i_M(l(y))^{-1}s(n)\,i_M(l(y)))\in L_1\times L_2$, then
evaluating `marginalPoint` at this point together with $l(y)\in L$ gives, after
cancelling $i_M(l(y))$,
$$ m(x)^{-1}p_0\,m(x)\cdot s(n)=i(\xi(x))\,j(n)=i(\xi(x)\,n), $$
by the orbit equation, `i_mul` and $j(n)=s(n)$. So $(x,n)\in K_0$.

## The presentation and the reference

`presentation` proves the conclusion for `Z`, and the final theorem only
unfolds the statement's binders.

1. Choose a compact $L_1\subseteq A\backslash M$ of positive measure. The
   quotient measure is inner regular and nonzero, so `exists_lt_isCompact`
   applied to the whole space gives one, and its measure is finite because it
   is compact.
2. Choose a compact neighbourhood $L_2$ of $1$ in $U_P$. The group $U_P$ is
   closed in $G$, hence locally compact, and its Haar measure is positive on
   $L_2$ and finite on it. $U_P$ is second countable as a subspace of $G$,
   which makes its Haar measure σ-finite.
3. `exists_bounds` gives $T_0,L_0$, and `RaoChartStatement`, applied to the
   chart `Z.chart` of the regular model, gives a box $W$ whose sets contain
   $T_0$ and $L_0$.
4. With the σ-finiteness of the parameter measure supplied by $W$,
   `RaoQuotientStatement` for $V$ gives the two pushforwards. The first is
   rewritten, using $j(n)=s(n)$, as the pushforward of
   $dy\otimes(d\nu\otimes dn)$ under
   $(y,x,n)\mapsto H\,m(x)\,j(n)\,k(y)$, which is the measure field of the
   `Presentation`.
5. The `Presentation` has maps $j,i,m,k$ and constant $c$. Its intertwining
   field is `i_conj`. Its triviality field holds because $j(n)=s(n)$ lies in
   $U_P$, where $\omega$ is trivial. For every $b$ in general position
   sufficiently close to $1$, `Z.shift` gives both
   $P.p(b)=j(a(b))\,p_0$ and $P.\delta(b)=c\,R.\mathrm{factor}(b)$.
   For each such $b$ and $\nu$-almost every $x$, $m(x)$ commutes with
   $j(a(b))$ and the orbit equation holds, so
   $$ m(x)^{-1}j(a(b))p_0\,m(x)=j(a(b))\,i(\xi(x))=i(a(b)\,\xi(x)), $$
   using that $d$ commutes with $j(G_0)$. The function identity is
   $\omega(m(x))\,h(y,g)=f(k(y)^{-1}i(g)k(y))\,\omega(m(x)k(y))$, by
   multiplicativity of $\omega$.
6. The `Reference` has map `LeviAverage.marginal`, measure field the second
   pushforward, and region $L_1\times L_2$. The region is measurable because
   $A\backslash M$ is Hausdorff ($A$ is closed) and $L_1,L_2$ are compact. The
   parabolic marginal is $dk(K)$ times $d\bar m\otimes du$ with $K$ compact,
   so the region has positive finite mass. For almost every $(y,x,n)$ the orbit
   equation holds, so a marginal in $L_1\times L_2$ gives $x\in T_0$ and
   $n\in L_0$ by `exists_bounds`. These lie in the sets of $W$, and the
   `inside` condition of $W$ gives the `inside` field.

The region $L_1\times L_2$ is compact, which is the last clause of the
statement. The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
