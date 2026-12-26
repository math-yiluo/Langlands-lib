# Support of the supplementary forms on the parameter space

In James Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, pp. 32–33 and 37–38, the difference after adding the theta correction
is evaluated by supplementary forms. The partition of unity requires a
compact bound for the parameters of their nonzero regular values for each
fixed test. `ClassSupport p F` states this for the form `F i` at the regular
index `i` with parameter `p i`. The corresponding functions on the index
set form `boundedClassValues p`, a submodule by finite union of compact sets.
The bound concerns the class parameter, which may incorporate the centre.
It imposes no compactness condition on the inverse image in the regular locus.

## Obtaining a bound

* `ClassSupport.of_supported` takes the compact set in `SupportedOnCompact`
  of `Local.CompactWeighted` and projects it by a continuous invariant map.
  A nonzero value forces the distribution support to meet the saturation,
  and the parameter is constant on the support.
* `ClassSupport.of_weighted_orbits` works directly with weighted integrals
  on the centralizer quotient, with the quotient measure, weight and scalar
  normalization given in the formula. For a compact-modulo-centre test,
  `bounded_weighted_orbitValues` bounds the ambient classes meeting the
  support, uniformly over central translates and weights. Take the inverse
  image under the proper map from Levi parameters to ambient parameters.
  Compatibility identifies the relevant Levi parameters in this compact set.

## Passage through the compact recursions

For an index `i`, take the singleton support `{p i}` and the trivial action
on the parameter space. The resulting `SupportedOnCompact` is equivalent to
`ClassSupport`. This lets `ClassSupport.recursion` apply `CompactSystem.support`
(Mœglin–Waldspurger VIII.1.9) to the weighted rows and the triangular
recursion defining the compact forms. Next `ClassSupport.stable` applies
`StableSystem.stableSupport` (VIII.2.5) to the ordinary compact forms. It
covers both the recursive subtraction and its evaluation on stable classes.
`ClassSupport.endoscopic` applies `EndoscopicFamily.compactIntegralSupport`
(VIII.3.9) for a single Levi datum, including the ambient transfers with the
coefficients of `EndoscopicFamily`.

`ClassSupport.transfers` treats the sum on a presentation of the original
distribution by transfers. Use `Computes` and the chosen presentation to
write the value as a finite sum. For each datum, map the individual compact
bound continuously to the original parameter space. A nonzero summand must
have nonzero argument, so the parameter compatibility required only for
such arguments suffices. Closure of `boundedClassValues` under finite sums
gives the result.

`OrdinaryCompactModification.bounded` takes the difference of the two compact
forms. `StableCompactModification.bounded` gives the bound when the stable
form is evaluated by recursive subtraction on ordinary tests. Both conclusions
have the shape required in `LocalCompactModification`. The recursions,
orbital presentations, properness and transfer compatibilities used by these
lemmas are input hypotheses. The module proves the support implications and
does not construct those data for a particular group.
