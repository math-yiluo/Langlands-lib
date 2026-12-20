# Reordering standard modules and detecting a product of heads

`Langlands.Endoscopy.CoTempered.TadicReorderingStatement` gives a sufficient
criterion for the [occurrence assertion](BadInduction.md) used in AGIKMS,
Lemma 7.1.1, pp. 119–120. Tadić, *On reducibility and unitarizability for
classical p-adic groups, some general results*, Proposition 1.3, p. 429,
motivates the conclusion. The criterion below is a separate deduction from
triangularity and an identity of supports. It does not assert multiplicity one.

## Exponents and standard modules

For a multisegment $d$, put
$$
 e(d)=\sum_{s\in d}\deg(\rho_s)\,\operatorname{len}(s)\,
                        \operatorname{mid}(s)^2.
$$
Here `mid` is twice the midpoint, so `exponentSquare` computes four times
the squared length of the real exponent vector. The conjugate dual on labels
is assumed to preserve degree. `ExponentLengths` assigns natural numbers
$w_{\rm GL},w_0,w$ to irreducible classes on the linear group of rank $k$
and on the smaller and larger classical groups. The hypotheses constrain
these functions on the representations used in the calculation.

For a standard induction with data $d$, `Leading` means that its specified
irreducible quotient is the head in the sense of `HasHead`, has weight $e(d)$,
and every other irreducible subquotient has strictly smaller weight. This
form of Langlands triangularity allows repeated factors with the same class.

## Reordering and support

Fix the induction $A$ from the linear group and the smaller classical group.
Write $D$ for a linear standard module with data $d$, $U(\tau_0)$ for a
smaller standard module with data $(m,\tau_0)$, and $T(\tau_0)$ for the
central induction formed from the zero-midpoint segments of $d$.
Write $d^+$ for `S.positive d`. It discards the zero midpoints and replaces
each negative segment by its reflected conjugate dual.

`StandardReordering` requires `Leading` for both inputs with heads
$\gamma,\pi_0$, temperedness of every irreducible class $\sigma$
embedding in $T(\tau_0)$, and an ordered standard induction $L$ for
$m+d^+$. Each $L(\sigma)$ must have a head satisfying `Leading`.
The remaining requirement is equality of these two supports.

* Take every pair of irreducible subquotients of $D$ and $U(\tau_0)$.
  Form their induction by $A$ and take the union of its irreducible
  subquotients over all pairs.
* Take the union of the irreducible subquotients of $L(\sigma)$ over the
  central classes $\sigma$.

This is the identity expected from exactness, induction in stages, invariance
of the semisimplification under reordering and reflection, and semisimplicity
of the central induction. It refers to the two full standard modules before
selecting their heads. `HasReordering` permits a choice of all the data for
a given pair of heads with $m$ positive, $\tau_0$ tempered and $U$
ordered. `CoversPairs` asks for such a choice for each pair of subquotients
of the two input standards. Their residual groups can vary. In particular
there is no hypothesis that arbitrary inducing classes have half-integral
exponents.

## Conclusions

1. For any pair with `HasReordering`, every irreducible subquotient $\pi$
   of $A(\gamma,\pi_0)$ satisfies
   $$
     w(\pi)\le w_0(\pi_0)+w_{\rm GL}(\gamma).
   $$
2. Fix $D,T$. For each pair of heads and each smaller standard presentation
   as above, assume `StandardReordering` for those models and `CoversPairs`
   for their factors. Then `TadicOccurrence D A T` holds. For each central
   member $\sigma$, a class with standard data $(m+d^+,\sigma)$ occurs
   in $A(\gamma,\pi_0)$.

An application to any particular group, including a full even orthogonal
group, must establish the standard module hypotheses there.
