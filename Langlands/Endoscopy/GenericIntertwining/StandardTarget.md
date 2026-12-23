# Transport of the standard integral to a conjugate target

This is a measure and representation calculation for the product of lifts in AGIKMS v3, §§1.7 and 2.1–2.3. It combines `Lift.fromStandard` and `Conjugator.targetMap` when a standard integral is computed after moving both parabolics to one Levi. The scale can be specified on the final quotient.

Let $a$ be a lift from $D$ to $E$, let $b$ carry the entire parabolic decomposition of $E$ to $F$, and suppose that the representative of $w$ is $baz$ with $z$ central in the Levi of $D$. Given a standard operator $J$ between the translated source and $E$, an equivalence of the inducing representations and a nonnegative real scale $c$, `Conjugator.fromStandard` first takes $c$ times `Lift.fromStandard` for $a$. It then applies the target translation by $b$ and the inducing-space correction of the lift product.

Assume that $b$ belongs to a subgroup $K$. Conjugation by $b$ takes a radical element into $K$ exactly when it already belongs to $K$. Applying this on representatives in both directions gives `targetQuotient_preimage_patch`.

Suppose that $J$ satisfies the standard smooth integral formula with a right invariant quotient measure assigning mass one to the image of the target radical intersected with $K$. Then `exists_realizes_fromStandard` gives the smooth integral formula for $w$ with a right invariant measure assigning mass $c$ to its corresponding patch. First apply the source transport and scale the measure. Push that measure forward by the quotient homeomorphism for $b$. The ambient group transport theorem preserves right invariance, the preimage lemma preserves the specified mass, and `realizes_target` gives the integral identity with the same central correction on the integrand and on the resulting vector.
