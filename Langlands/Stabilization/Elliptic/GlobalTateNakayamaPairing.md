# Comparing norm-zero tensor classes along an inflation

The module `GlobalTateNakayamaPairing` contains a purely group-cohomological comparison
lemma used to show that the global Tate–Nakayama map does not depend on the choice of
splitting field. It works in the namespace
`Langlands.Stabilization.Elliptic.GlobalTateNakayama` and builds on the norm-zero
cocycle of `Langlands.Cohomology.Tate.NormZeroCocycle` and the exponential cup product
of `Langlands.Endoscopy.LocalDuality.ExponentialCup`.

## Main result

`character_eq_of_inflation` is the following statement. Let $\pi:G'\to G$ be a
surjective homomorphism of finite groups. Let $A$, $D$ be representations of $G$ and
$A'$, $D'$ representations of $G'$ (over `IntegralScalar`, with $D'$ free of finite
rank). Let $\iota:A\to A'$ and $\tau:D\to D'$ be linear maps with
$\iota(\pi(g)v)=g\,\iota(v)$ and $\tau(\pi(g)y)=g\,\tau(y)$. Let $a$ and $a'$ be
two-cocycles of $G$ in $A$ and of $G'$ in $A'$, and let $m\in\mathbb N$, such that

- $\iota\circ a\circ(\pi\times\pi)$ and $m\,a'$ differ by the coboundary of some
  $\beta:G'\to A'$,
- the class of $a'$ has additive order $|G'|$, and
- $m\,|G|=|G'|$.

Let $x\in D$ and $x'\in D'$ have norm zero. If the norm-zero tensor cochain of $x'$
(built from $a'$) differs from $(\iota\otimes\tau)$ applied to the inflated norm-zero
tensor cochain of $x$ (built from $a$) by a coboundary in $A'\otimes D'$, then every
character $\kappa$ of $D'$ fixed by $G'$ satisfies $\kappa(x')=\kappa(\tau x)$.

The inflation hypothesis is the shape in which the inflation property of a family of
global fundamental classes is recorded (`FundamentalClass.Inflation`), with $m=[L:E]$.

## Proof

The exponential cup product (`exponentialCup` applied to `normZeroCocycle`) provides,
for the fixed character $\kappa$ of $D'$, a dual one-cocycle $b'$ of $G'$ and an additive
logarithm $L:D'\to\mathbb C$ of $\kappa$ with
$b'(g)(y)=L(g^{-1}y)-L(y)$ (an exponential boundary). The lemmas

- `pulledBoundary`, `pulledBoundary_comp` and `pulledBoundary_isDualCocycle`

pull $b'$ back along $\pi$ and $\tau$ to a dual one-cocycle $b$ of $G$ on $D$:
$b(h)=b'(g)\circ\tau$ for a chosen preimage $g$ of $h$. By the boundary formula and
the equivariance of $\tau$, $b(h)(y)=L(\tau(h^{-1}y))-L(\tau y)$, so $b(\pi g)=b'(g)\circ\tau$
for every $g\in G'$, whatever preimages were chosen.

The evaluation property of `normZeroCocycle` says that the evaluation cup product of
$b$ with the norm-zero tensor cocycle of $x$ is a two-cocycle $c$ of $G$ in $A$ whose
class is $s\,[a]$, where $s$ is the dual sum of $b$ at $x$; likewise the evaluation cup
product of $b'$ with the norm-zero tensor cocycle of $x'$ is a two-cocycle $c'$ of $G'$
whose class is $s'\,[a']$, with $s'$ the dual sum of $b'$ at $x'$.

The lemmas `evaluationCup_add`, `evaluationCup_principal` and `evaluationCup_inflate`
show that the evaluation cup product is additive, sends a coboundary in $A'\otimes D'$
to a coboundary, and is compatible with inflation along $\pi$, $\iota$, $\tau$. With the
hypothesis on the norm-zero cochains they express $c'$ as $\iota\circ c\circ(\pi\times\pi)$
plus a coboundary. Writing $c=s\,a+\delta e$ and using the hypothesis on $\beta$, this
gives $[c']=s\,m\,[a']$ explicitly. Hence $(s'-s\,m)[a']=0$, and since $[a']$ has order
$|G'|$, the integer $s'-s\,m$ is $k\,|G'|$ for some $k\in\mathbb Z$.

`dualSum_eq` computes the dual sum of an exponential boundary at a norm-zero vector:
it is the order of the group times the logarithm. So $s'=|G'|\,L(x')$ and
$s=|G|\,L(\tau x)$. Using $m\,|G|=|G'|$ and cancelling $|G'|$ gives
$k=L(x')-L(\tau x)$. Two logarithms differing by an integer have the same exponential
(`periodExp_eq_iff`), so $\kappa(x')=\kappa(\tau x)$.

The remaining declarations (`integralLinear`, `contractRight_tmul`, `tensor_ρ_tmul`,
`contractRight_mul`, `tensor_map_equivariant`, `contractRight_map`, `period_ne_zero`)
are bookkeeping for contractions of tensors with dual vectors and for the action on
tensor products.
