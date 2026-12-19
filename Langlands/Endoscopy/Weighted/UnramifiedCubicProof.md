# The positive class of the unramified cubic norm-one torus

`Langlands.Endoscopy.Weighted.unramifiedCubic` proves
[`UnramifiedCubicStatement`](UnramifiedCubic.md). The sign comes from
evaluating a finite cocycle at arithmetic Frobenius and computing its
cup value with the same choice of fundamental class.

## The difference lattice and a detecting character

Let $K=F^{\mathrm{sep}}$ and let $E$ be `finiteUnramifiedFieldOfDegree`
of degree three. Its unramifiedness and degree follow from the two
corresponding properties of this construction. The finite separable
norm-one group is a torus by `WeilGm.normOne_isTorus_of_finite_separable`.
Both it and the Weil restriction split over $E$ by the embedding
isomorphisms. In `arithmetic_lift`, surjectivity of the absolute residue
map gives a lift $\sigma$ of arithmetic Frobenius. Compatibility with
restriction and injectivity of the finite residue map identify
$g=\sigma|_E$ with the finite unramified Frobenius. Its cyclic
coordinate is $1$ modulo three.

In `geometric_lattice` the three embeddings in order are the inclusion
$a$, then $\sigma a$ and $\sigma^2 a$. Choose $\nu=e_a$ in the
embedding coordinates of the Weil restriction. The difference
$\sigma\nu-\nu$ has coordinate sum zero, so it lifts to a cocharacter
$x$ of the norm-one torus. In those coordinates,

$$
 x=(-1,1,0),\qquad \sigma x=(0,-1,1),\qquad
 x+\sigma x+\sigma^2 x=0.
$$

For every sum-zero vector $m$, `difference_basis` gives
$m=-m(a)x+m(\sigma^2 a)\sigma x$. Thus $[x]$ generates the
coinvariants and $3[x]=0$. The coefficient sum modulo three takes
the value $1$ on all three translates of $x$, so it is invariant
under $\sigma$ and hence under the full action, which factors through
$\operatorname{Gal}(E/F)$. In `cubic_lattice`, character separation
on $\mathbb Z/3$ supplies a complex character nontrivial at $1$.
Its composite with the coefficient sum gives the fixed dual point
$\kappa$. Both $[x]$ and $\zeta=\kappa(x)$ have order three.
Consequently the torsion coinvariants have three elements, and any
element on which $\kappa$ takes the value $\zeta$ has underlying
coinvariant $[x]$.

## A finite cocycle and its cup value

Write $\pi$ for `localUniformizer F`. In `carry_invariant`,
`invariant_unramified` and `spectralUnramifiedInvariant_cyclicClass`
evaluate the invariant of the cyclic carry class for $\pi$.
The normalized order of $\pi$ is one, giving $+1/3$ modulo
$\mathbb Z$. This makes the carry class a finite fundamental class.

In `finite_cocycle`, the equivariant bijection given by extension of
cocharacters from $E$ to $K$ lifts $x$ to $w$ and transfers
the three-term relation. Apply `finiteTensor` to the torsion class
of $w$ and the fundamental class above. The resulting tensor
cocycle is represented by `normZeroCochain`. At $g$ the summand
indexed by $t$ is

$$
 \bigl(\operatorname{carry}(1,\operatorname{coord}(t))\cdot\pi\bigr)
 \otimes (gt)w
$$

in additive notation for $E^\times$. Only $t=g^{-1}$ gives a
carry, and it gives one. Thus `generator_value` yields
$\pi\otimes w$. By `torusSplitting`, coefficient evaluation and
inflation give a locally constant geometric cocycle $z$. Evaluation
commutes with extension by `extend_uniformizer`, so $z(\sigma)=x(\pi)$.
The cocycle depends only on restriction to $E$, hence is trivial on
inertia. Applying `exponentialCup` to the pullback of $\kappa$ along
the same lattice extension gives `HasTorusValue` for $y=[z]$ with
value $\kappa(x)$.

## Transporter and signs

The cocycle identity at $(\sigma^{-1},\sigma)$ and equivariance of
uniformizer evaluation give
$z(\sigma^{-1})=(-\sigma^{-1}x)(\pi)$. Put $b=\nu(\pi)$.
Compatibility of evaluation with the inclusion into the Weil
restriction identifies the image of $z(\sigma)$ with
$b^{-1}\sigma(b)$. Both sides of the transporter formula depend
only on restriction to $E$. The identity case is immediate, and
the cocycle law gives the case of $\sigma^2$ from that of $\sigma$.
This proves the formula $b^{-1}\gamma(b)$ for every $\gamma$.

Finally `torusDuality` gives the class isomorphism $d$, so
$H^1(F,T)$ has three elements. The characterization `IsTorusClassMap`
turns the cup calculation into $\kappa(d(y))=\zeta$. The detection
argument identifies the underlying coinvariant of $d(y)$ with
$[x]$, and its nontrivial value forces order three. Inverting either
the class or the character gives $\zeta^{-1}$, distinct from
$\zeta$ since three does not divide two.
