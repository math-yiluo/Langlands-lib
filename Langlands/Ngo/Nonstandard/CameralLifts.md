# Transporting cameral lifts and evaluating on tori

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §§1.4.3–5, pp. 13–14 and the paragraph following Lemma 1.12.6, p. 25, describes the torus over a regular parameter by twisting and uses the correspondence of the covers to transport a torus isogeny. These definitions and identities describe the local calculation in the evaluation charts of [cameral tori](../CameralTorus.md).

## Comparison of lifts

Let $M,N$ be Cartan twists over the same base $S$ using a common outer torsor. Take isomorphisms $g,h$ on Cartan and quotient spaces making the square of covers commute. For a parameter $c$ on a scheme $Z$ over $S$ and a test $T$ over $Z$, `cameralLiftEquiv` takes a lift of $c$ to one of $h(c)$ by applying $g$. Applying $g^{-1}$ gives the inverse. The lift equation for the inverse follows after composing with the monomorphism $h$. Associativity of composition gives `cameralLiftEquiv_restrict`.

Suppose the actions are intertwined by $g$ and a [Weyl scheme isomorphism](PairedWeylTwist.md) inducing $e$ on the labels. Then `cameralLiftEquiv_move` identifies the translated lifts for $(w,d)$ and $(e(w),d)$. The translation acts by the inverse Weyl label in the original frame, so the calculation uses $e(w^{-1})=e(w)^{-1}$.

## Local homomorphisms

Choose a common frame $s$ over $T$ and lifts $x,y$ for the two tori $J,K$. For an integral linear map $l:X_B\to X_A$, `cameralMap` is a homomorphism $J(T)\to K(T)$. In the evaluations at $(s,x)$ and $(s,y)$ it is precomposition by $l$. In particular, `eval_cameralMap` gives
$$
 K_{s,y}(f(t))(\chi)=J_{s,x}(t)(l\chi).
$$
The lifts may be chosen independently in this formula. In the application one can take $y$ to be the transport of $x$.

* `cameralMap_restrict` follows by evaluating both sides on each character and applying naturality of both charts.
* `cameralMap_change` shows invariance under two simultaneous changes of charts with the same outer label when $l$ intertwines their actions on characters. After evaluation in the new target chart the claim reduces to that intertwining equality.
* `cameralMap_pow` uses a reverse linear map $m$ with $lm=n\,\mathrm{id}$. Evaluating the composite on a character $\chi$ gives evaluation at $n\chi$, hence the $n$th power on points.

These identities concern sections on tests with chosen frames and lifts. They do not assert descent to a global homomorphism.
