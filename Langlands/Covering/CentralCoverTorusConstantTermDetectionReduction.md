# Reduction of split-torus constant term detection to Fréchet continuation

`coverTorusConstantTermDetectionReduction` proves

```text
CoverEisensteinMeromorphicContinuationStatement.{u,v} →
  CoverTorusConstantTermDetectionStatement.{u,v}
```

The premise provides meromorphic charts in spaces of uniform moderate growth with automorphic values on the charts' domains of holomorphy. The conclusion is detection by the constant term along the inducing parabolic for finite linear combinations of line jets after pointwise scalar regularization. It uses the given presentation of the inducing parabolic and the given scalar continuation.

The proof identifies the inducing parabolic and Levi with those of a standard parabolic by equality of their ranges. The split-torus Levi forces the source index to be minimal, so the given Iwasawa compact works for every standard parabolic. Transport of the radical lift, the character parameter and the regularity inequalities identifies the two convergent Eisenstein series. The cuspidal pairings along every other standard parabolic vanish on a sufficiently regular chamber by `coverTorusRegularCuspidalVanishing`.

The scalar identity theorem compares point evaluations of the Fréchet continuation with the given scalar continuation on the common good sets of their charts. Continuity then identifies the regularized evaluations with the given holomorphic family on each chart's full good set inside the regularization domain. The observations separate points of the uniform-growth space. Local regularization gives a weakly holomorphic representative of the family in that space and identifies it with the scalar times the Fréchet continuation on the chart's good set.

The cuspidal pairings are continuous linear observations in every chart. For a negative growth exponent the proof uses the continuous map into the space with exponent zero. The same scalar identity theorem extends the convergence-chamber vanishing along every other standard parabolic to the chart good sets. The corresponding observations of the regularized family vanish on a neighborhood by continuity.

The automorphic line-jet theorem represents the given jet combination by an automorphic element of the same growth space. Evaluation gives the required function on the covering, and the cuspidal observations of this element vanish along the other standard parabolics by differentiation. Along the source parabolic the hypothesis gives a zero constant term. Equality of radical ranges and uniqueness of the unipotent lift identify the normalized constant terms for the two presentations. Separation by the standard cuspidal pairings gives vanishing of the automorphic element as a function.
