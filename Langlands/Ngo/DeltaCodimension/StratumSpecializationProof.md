# Specialization of a twisted Cartan lift

`Langlands.Ngo.DeltaCodimension.stratumSpecialization` proves
[`StratumSpecializationStatement`](StratumClosure.md). Let $R$ be a valuation
subring of $K$, with maps $\varphi:k\to R$ and $\psi:R\to L$ as in the
statement. Write $A_k$ for the toral algebra, $D$ for its full root
discriminant, $e=\operatorname{ord}(w)$ and $t=u^e$. The quotient arc $a$
has coefficients in $R$. We start with a twisted Cartan lift $v$ over
$K[[u]]$ of its generic fibre.

## Integral evaluation

Restrict evaluation at $v$ along `toralScalarMap` to obtain
$f:A_k\to K[[u]]$. For each $p\in A_k^W$, express $p$ in the chosen
basic invariants $F$. Evaluate this polynomial at $a$ using $\varphi$ on
coefficients and then substitute $u^e$ for $t$, obtaining $q(p)\in R[[u]]$.

By [`generatorExtension`](GeneratorExtensionProof.md), extension of
invariants to $K$ acts on the polynomial presentation by mapping its
coefficients. Thus `invariantArc_map` and the defining equality for the
generic lift identify $f(p)$ with the image of $q(p)$ in $K[[u]]$.
In particular all invariant values are integral. By
`invariantScalarMap_discriminant` the value $f(D)$ is the expansion of the
generic discriminant. Expansion carries its unit leading coefficient from
degree $d$ to degree $ed$ and puts zeros in all intervening degrees.

Using the good characteristic hypothesis, apply
[`toralOrbitIntegral`](ToralOrbitIntegralProof.md) to $f$ at degree $ed$.
Every coefficient of every $f(b)$ belongs to $R$. Taking these coefficients
in $R$ gives a ring map $g:A_k\to R[[u]]$. Injectivity of
$R[[u]]\to K[[u]]$ proves its ring laws, the identities $g(p)=q(p)$ on
invariants and its prescribed action on constants.

## The specialized lift

Apply $\psi$ coefficientwise to $g$. For each $n$, the coefficient of
$u^n$ on linear functions of characters gives an additive map $X\to L$.
Extending it linearly yields a form $z_n$ on $L\otimes_{\mathbb Z}X$.
In `represent_toral_arc`, equality on the linear functions implies that
`toralArc z` evaluated on every extended toral function agrees with this
specialization of $g$.

Write $a_n(b)$ for the coefficient of $u^n$ in $g$ applied to the linear
function of $b\in X$. The twist on $v_n$ implies
$$
  \varphi(\zeta)^n a_n(w^{-1}b)=a_n(b)
$$
in $R$ by injectivity into $K$. Here `Local.lieAction_apply` accounts for
the inverse of $w$. Applying $\psi$ proves the twist on $z_n$ since linear
forms on the extended lattice are determined on $1\otimes b$.

## Exact orders and quotient coordinates

Let $s_i\in R[[u]]$ be the value under $g$ of the linear function of root
$i$. Its generic order is $m_i$, so its coefficients below $m_i$ vanish
in $R$. The product is $g(D)$, and additivity of order over $K$ gives
$\sum_i m_i=ed$. Factoring $u^{m_i}$ from each $s_i$ and taking the
constant coefficient of the remaining product gives
$$
 [u^{ed}]g(D)=\prod_i [u^{m_i}]s_i .
$$
The left side is a unit in $R$ since its inverse in $K$ belongs to $R$.
Its image under $\psi$ is nonzero, so every factor remains nonzero.
Thus every specialized order is exactly $m_i$.

Finally `invariantArc_map` over $L$ gives the expanded quotient value on
each extended invariant as the image of $q(p)=g(p)$. This is its value at
$z$. Compatibility of the generators $H$ with $F$ includes every basic
invariant over $L$ among these extensions. Polynomial algebra
extensionality in `invariantArc_ext` gives equality on all invariants over
$L$, completing the `rootStratum` membership proof.
