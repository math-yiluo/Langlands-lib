# Evaluating place ratios on cocharacter divisors

The Tate cup product in Kaletha, *Global rigid inner forms and multiplicities
of discrete automorphic representations*, §3.1, pairs the third component
of a Tate cocycle with a degree-zero cocharacter divisor. We express this
pairing using the place ratios from `PlaceRatios` and the finite quotient
norm from `DivisorNorm` (§3.7, Lemma 3.7.6).

Fix a reference place $b$. For a place ratio $x$ and a finitely supported
divisor $f$ with cocharacter coefficients, `Index.divisorEval` computes

$$
E_b(x,f)=\prod_w f(w)(x(w,b)).
$$

The values are geometric points of the target commutative group scheme.
Evaluation is additive in the divisor, written multiplicatively on points,
and `evalRatios` gives a homomorphism in $x$. The ratio identity gives
$E_c(x,f)=E_b(x,f)\,(\deg f)(x(b,c))$. Thus `divisorEval_eq` removes
the reference place when the degree is zero.

Suppose the level splits the coefficient action. For a degree-zero divisor
of norm zero, `Index.divisorPairing` takes the homomorphisms
$x\mapsto E_b(x,r f)$ indexed by finite Galois elements $r$. Equivariance
follows by translating the place, divisor and ratio together and then
changing the reference place back. The product of these homomorphisms
is trivial since it evaluates the norm of $f$. These are the two conditions
on a `CupPairing` needed for the degree minus one input of the cup product.
