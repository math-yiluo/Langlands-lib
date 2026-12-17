# Descent of invariant tensors along a finite deck torsor

`Langlands.Representation.deckInvariantsEquiv` implements the elementary
fixed-vector calculation for a product of free deck orbits. It is useful
when localizing the invariant dimension in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Corollary 4.9.4, printed p. 70.

Let $G=W\rtimes_\varphi\Theta$, with $\Theta$ finite. Let $V$ carry a
$K$-linear action $\tau$ of $G$ whose restriction to $W$ is $\delta$.
For a finite set $I$, write
$$D\simeq\prod_{i\in I}\prod_{\theta\in\Theta} Q_i$$
via a $K$-linear equivalence $e$. Each $Q_i$ is a module over a commutative
$K$-algebra $R$, with an $R$-linear representation $A_i$ of $W$.
The operators $F_g$ on $D$ are required to satisfy
$$e(F_g d)_{i,\theta} = A_i(\varphi(\theta)w) e(d)_{i,\theta t},
\qquad g=(w,t).$$
This convention indexes a coordinate by the deck element whose action
moves it to the identity coordinate. It follows from the multiplication
$(1,\theta)(w,t)=(\varphi(\theta)w,\theta t)$.

`DeckInvariants.coordinates` distributes the tensor product over both
finite products. It sends $v\otimes d$ to
$e(d)_{i,\theta}\otimes\tau(1,\theta)v$.
`coordinates_action` computes the resulting action on arbitrary tensors
by linearity. A tensor fixed by every $\tau(g)\otimes F_g$ has constant
coordinates in $\theta$ by invariance under $(1,t)$. Its value at $1$
is fixed by the diagonal $W$-action on $Q_i\otimes_K V$ by invariance
under $(w,1)$. Conversely, a family of such fixed tensors extends
constantly in these coordinates and is fixed by every $g$. These two
linear maps are mutually inverse. The calculation permits empty $I$ and
makes no assumption on the characteristic relative to $|\Theta|$.
