# Detecting lifts of local points along immersions

`Langlands.GroupScheme.localImmersionLifting` proves
`LocalImmersionLiftingStatement`. The proof uses scheme-theoretic density so
that the injective coefficient change can also be applied to dual numbers.

For a map $s:\operatorname{Spec} O\to Y$ and an immersion $X\to Y$,
`liftLocalSpec` factors the immersion as a closed immersion $X\to Z$
followed by an open immersion $Z\to Y$. The local map $O\to\kappa$ carries
the closed point of $\operatorname{Spec}\kappa$ to that of
$\operatorname{Spec} O$. The lift over $\kappa$ therefore places the image of
the closed point in the open image of $Z$. Every point specializes to the
closed point, so the whole map factors through $Z$.

The lift over $K$ agrees over $Z$ by monicity of the open immersion.
Injectivity of $O\to K$ gives scheme-theoretic dominance on spectra by
`isSchemeTheoreticallyDominant_specMap`. The Library lemma
`exists_lift_of_isSchemeTheoreticallyDominant` now gives the lift through
the closed immersion. `liftLocalPoint` checks the resulting map respects the
base by composing the factorization with the structure map of $H$.

For an identity tangent vector, apply `liftLocalPoint` with the injective
map $O[\varepsilon]\to K[\varepsilon]$ and the augmentation
$O[\varepsilon]\to O$. The map on dual numbers is injective on both
coefficients. A dual number is a unit exactly when its constant term is a
unit, so the source is local and the augmentation is local. The augmented
point lifts by the identity. By monicity of the immersion, the lift over
the dual numbers itself reduces to the identity. This gives the required
element of the Lie kernel.
