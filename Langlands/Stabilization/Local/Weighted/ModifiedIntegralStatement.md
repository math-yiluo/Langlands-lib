# Comparison of the perturbation sums and height support

`ModifiedIntegralLaws` combines the rank-one calculation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.4 (2), pp. 191–193, with the comparison in II.1.5,
pp. 194–196, and the cutoff of II.1.6, p. 197. The reference sum and
limit are `ArthurData.arthurSum` and `ArthurData.arthurWeightedJ` of
II.1.2 (2), pp. 185–189, with precisely the quotient measure,
discriminant, absolute value and half parameter of `ModifiedIntegral`.

Suppose the integral characters of all nonzero restricted roots are
nonzero. The general-position filter is nontrivial. The split
rank-one construction satisfies `HasArthurSums`. If all centralizer
roots are indivisible, this construction gives Arthur's sum term by
term and the two limits coincide.

For any centralizer vectors the family is the product of Arthur's
family and the family of exponent differences $d$. Suppose the
positive integer multiples of the indivisible centralizer roots
partition the roots, `HasArthurSums` holds, and the split characters
respect positive multiples on each restricted root string. Then

$$
 \sum_{n\ge1,\ n\alpha\in\Sigma(A_{\tilde M})} d(n\alpha)=0
$$

for every indivisible restricted root $\alpha$. Near one in general
position, the comparison family on each chamber and its prime
coefficients equal those with residual bases $|n|_F$ at $n\alpha$.
These constants retain the effect of small residue characteristic.

If $\omega$ is nontrivial on the embedded neutral Levi centralizer,
both the sum and the limit vanish. For every choice of vectors, the
perturbation sum near one satisfies

$$
 W_t(f(b\circ\tilde H_G))=b(\tilde H_G(\gamma))\,W_t(f)
$$

simultaneously for all tests and multipliers. Whenever $W_t(f)$
converges, the modified integral of the cut test is the corresponding
multiple of this limit. Any compact test agreeing with an almost
compact input on that height fibre gives the same `limUnder` as the
singleton slice. The latter equality follows from equality of germs.
The general existence and error estimate of II.1.5 (3) also require
the descent of the sums and estimates on proper Levis.
