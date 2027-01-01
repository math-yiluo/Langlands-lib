# Marking at every origin and on a stable class

`descentSourceTransport` proves [DescentSourceTransportStatement](DescentSourceTransport.md).
The factorization through the centre comes from Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.6.2, pp. 381–382.
The proof works in the [coordinates of stable pairs](StableParameters.md)
of vol. 2, VII.1.1, pp. 749–750. Write $[t,e]$ for `C.present t e`.

## Changing the origin

The fibre relation identifies $(t,e)$ with
$(tz\,y/\theta(y),z^{-1}\cdot e)$ for $z\in Z$ and $y\in T$.
Starting at $(1,z\cdot e)$ cancels the inverse translation, giving
\[
  [z\,y/\theta(y),e]=[1,z\cdot e].
\]
This proves the translation formula for every factorization of $t$.
Applied to the witnesses in [Marked](DescentStrict.md), it gives
`Marked.exists_origin`, a presentation $\mu_p=[1,e']$.

Now take any given presentation $\mu_p=[t,e]$. Applying `Coordinates.fibres`
to $[1,e']=[t,e]$ recovers $t=z\,y/\theta(y)$ for some $z,y$, even if the
original marking used a different origin. Conversely, such a factorization
of this $t$ gives witnesses for `Marked p` at $e$.

## Changing the representative

Suppose `FullCentre C` holds and $p$ is marked. Every Weyl element fixes
$\mu_p=[1,e']$. If $q$ represents the same stable class, the lemma
[`Pair.mu_of_class_eq`](ExceptionalParametersProof.md) gives $\mu_q=\mu_p$.
It descends the test of equality to $\mu_p$ through `Quot` because the
Weyl permutation in `Related` fixes $\mu_p$ and is injective. Thus the
marking witnesses work for $q$ as well. Exchanging the pairs proves the
reverse implication.

For each $\sigma$, `Pair.fixes` and Weyl invariance give
\[
  \omega_p(\sigma)\bigl(\mathrm{base}(\sigma)\mu_p\bigr)
  =\mu_p=\omega_p(\sigma)\mu_p.
\]
Cancelling the permutation proves Galois invariance. Together with $e'$
this gives `FixedOrigin C p.mu`. The argument only uses the Weyl fixation
clause of `FullCentre` and does not identify the two cocycles.

## The pinned origin

In a supplied [model](ParameterCoordinates.md) over a number field, the
pinned origin is the class of $1$ in $Z/(1-\theta)Z$. By `Model.present_mk`,
$[t,\overline{1}]=\mathrm{conorm}(t\cdot 1)=\mu_p$ for the given lift $t$.
The first criterion applies since `Model.coords` uses the frame's torus,
centre and twist. Both the criterion and this specialization hold without
`FullCentre`. The factors are geometric points, with no assertion that they
are rational over the base field.
