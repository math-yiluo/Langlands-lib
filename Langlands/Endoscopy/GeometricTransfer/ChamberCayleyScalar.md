# A common scalar for derivative jumps

This module uses Harish-Chandra's jump identity and regularity in the
Library for a simple noncompact imaginary wall. It supplies an estimate
for the comparison of germs in Mœglin–Waldspurger, vol. 1, I.5.2, proof
of (3), pp. 122–123. The notation is that of `Cayley.Wall`.

## Selection along the path

`normalWord F w t` evaluates the original derivative word on the normal
curve through $s(t)$, using the rho-cover extension convention of the jump
identity. `transformedWord F w t` evaluates the Cayley-transformed operator
on the smooth extension at $z(t)$. `Factor c` means that for every
sufficiently small positive $t$, for every test $F$ and word $w$, if the
normal word has limits $r,l$ from the positive and negative sides then
$$
 r-l=c(t)\,\mathrm{transformedWord}(F,w,t).
$$
`exists_factor` chooses such a function pointwise using
`Langlands.RealReductive.invariantIntegralJumpIdentity`. No regularity of
the choice is imposed. `exists_test` equips any Schwartz function with a
suitable transformed extension by
`Langlands.RealReductive.invariantIntegralRegularity`.

## Uniform estimates

`Cayley.bounded_word` uses the same regularity theorem at weight zero and
finiteness of the Schwartz seminorms to bound an arbitrary fixed word of
a smooth extension on the whole imaginary-regular locus. For each test
and word, `limits` uses this bound for the word prefixed by the normal
direction and `exists_tendsto_rhoCoverIteratedDerivative_of_wall` to get
both limits. The bound for the original word then controls the limits
uniformly in $t$. Indeed on a punctured normal interval the curve is
regular, so the derivative there agrees with that of the smooth extension.
Only the size of this interval need vary with the wall point. The triangle
inequality bounds the jump.

`Factor.bound` thus bounds the product of $|c(t)|$ and the norm of each
fixed transformed word as $t$ decreases to zero. This estimate also applies
when the transformed value of the empty word vanishes. `Factor.word`
requires in addition that $t^k |c(t)|$ be bounded for some natural $k$.
If every ordinary transformed derivative along the path belongs to
`B.Word x`, it applies `Cayley.word_twist` and multiplication by this
coefficient to give membership of every trace of the test in `B.Word x`.
The bound on the scalar alone is a separate hypothesis here.
