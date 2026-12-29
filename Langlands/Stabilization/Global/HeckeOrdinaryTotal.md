# Summing the connected comparison over elliptic classes and radii

Arthur, *The Endoscopic Classification of Representations*, §3.2,
pp. 134–135, gives (3.2.3) at fixed radius and uses extension by zero
for a component of a $K$-group. Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, II, X.5.8, pp. 1216–1217, define the
stable discrete distribution by subtraction of proper contributions.
`HeckeOrdinaryTotalStatement` compares these expressions for the ordinary
spectral systems of `HeckeOrdinarySites`. Joint absolute convergence
and the resulting independence of the order of summation are deductions
in this formulation.

## Inputs and conclusions

Fix an ordinary diagram and its Hecke tests. `D.Covers R` supplies the
hypotheses of ordinary stabilization on cofinal levels. These include
admissibility, realization of Hecke matches at finite levels, normalized
radius shifts, the spectral expansions, spherical hypotheses and the
auxiliary, stable and difference covers. `HeckeOrdinarySites.Data` and
`Data.Hypotheses` give the ordinary spectral systems on the quasisplit
sites, with their inputs, size preservation and orbital product readings.
`Heights` requires height coordinates satisfying `HeightRead` at every
such site. Principal relevance is required if the ambient site is
quasisplit. Construction of these inputs belongs to the ordinary trace
formula, endoscopy and spectral comparison. The result is conditional on
them.

For a Hecke test $f$ at a site $i$, let $x$ denote its projected test on
the chosen component, extended by zero elsewhere. For an elliptic class
$d$ and a nonnegative real radius $t$, `value` is the ordinary evaluation
$V_d(t)$ on $x$. It is the residual for the quasisplit self class and
the ordinary transferred value otherwise. In particular the principal
class, when present at a nonquasisplit site, stays in the proper list.
`entry` is $\iota_d V_d(t)$ and `total` is the sum of the component
invariant traces over all radii. `Conclusion` includes the component
identities and the character expansion on estimated representatives.
It gives the fixed-radius comparison and proves that the following sums
converge with the indicated common value.

$$
\sum_{(d,t)} \iota_d V_d(t)
 = \sum_d \iota_d \sum_t V_d(t)
 = \sum_t I_{\mathrm{disc},t}(x).
$$

Each proper link has a matching Hecke test. For **any** such match,
`StableValue` identifies the unweighted class sum with the target
`stableDiscrete` on every lift for every compatible height system. It
also asserts existence of a height system and of lifts. Moreover,
`refined` allows a separate change of auxiliary group at each radius.
The hypotheses are exactly validity of the refinements at the respective
radii and matching for the extended source test. The resulting stable
values still sum to the same class total. Existence of those changes is
not asserted.

When the source is quasisplit, `OnLifts` gives the ordinary invariant
trace on each lift, identifies the residual sum with `stableDiscrete`
and expresses the proper distribution on the lift as a sum over proper
classes with radii summed first. Thus the proper term subtracted in the
ordinary spectral formula is computed from the same class totals.

## Proof

`stable` applies `Data.Hypotheses.on_lifts` to the actual spectral
systems and uses uniqueness of the radius sum. `target` applies this at
the next site, using `heckeProper` to identify every transferred value.
`exists_matches` supplies the matching test even for an inactive class.
The self case uses `stable` directly, so `by_class` gives summability
in the radius for every class. `Refinement.term_eq` gives the comparison
for each change of auxiliary group.

`joint` uses `HeckeAuxiliaryRead.bounded` and `outside` to obtain a single
finite set of proper classes supporting the evaluations for all radii.
The set of self classes is subsingleton. Hence the sums of the norms in
the radius have finite support in the class variable. The nonnegative
product summability criterion gives absolute convergence on the product.

`shell` uses the quasisplit difference identity or the difference cover
for the other case. It inserts the principal class with coefficient one
by `HeckePrincipal`. `both` sums the product by its two projections.
Finally `onLifts` restricts the product to the proper subtype. Summing
the proper terms at each radius and then summing over the radii gives
the proper distribution by `on_lifts`. Reversing these sums gives the
claimed series of class totals.
