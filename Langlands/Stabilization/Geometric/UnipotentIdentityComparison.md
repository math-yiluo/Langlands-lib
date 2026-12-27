# Coefficient comparison by return on the identity parts

This is a conditional assembly of the coefficient conclusions in James
Arthur, *A stable trace formula I*, §7, Global Theorem 1, following
*III*, §9, pp. 128–131. The coefficient system contains both the ordinary
and the elliptic ranges. The conclusions here are the unipotent
comparison and the elliptic comparison on admissible indices. In the
quasi-split case the latter includes vanishing on the admissible extended
elliptic indices outside the stable subset.

## Choosing the place

`CommonReturn` records a place and the return data for each member of a
finite set of cases at the same original level. `HasClasses.commonReturn`
intersects the cofinite sets of the individual return constructions and
removes a prescribed finite list. Infinitude of the finite places gives
a witness. No uniformity over infinitely many initial cases is asserted.

`archSet` is the image of the set of infinite places. Every case in the
system contains all of them. Thus, if it contains no finite place, its
level is exactly `archSet`, so a single interval family based there can
be used for all such cases.

## Two comparisons

`HasClasses.comparison` identifies the case with its realized Hecke
system. If there is a finite place, `HeckeSystem.comparison` uses the
admissible trace data there at the original level. Those data include the
geometric and spectral reductions of III, Proposition 2.2, the later local
conclusions and the discrete spectral comparison needed for (9.3)–(9.4).
The Hecke coefficient calculation uses localization on the selected parts
of I (2.8) with equal place sets.

Otherwise `HasClasses.returns` permits a choice of a single finite place.
The trace comparisons there give stable sources for the enlarged groups.
The ordinary interval integrals and the comparison of restriction columns
with extension classes give the return on the identity parts. The
contraction takes the individual coordinates before passing to scalar
sums, avoiding a hypothesis on projection of general elliptic products.
At the original level the regular normalization and stable basis give
the stable span required by `IdentityReturn.unipotentComparison`.
The proof then applies descent at the original places, using II,
Proposition 2.1 and Corollary 2.2 through the invariant and stable descent
hypotheses. Translation of regular orbits and the regular normalization
preserve the stable kernel in this last step.

`HasClasses.simultaneous` uses the uniqueness clause of coefficient
induction to identify any proposed solution with the solution used by
the family. Its hypotheses include local finiteness, elliptic support and
bounded preimages in the coefficient system inputs. It applies the two
comparisons to each setting of that system.

## Scope of the inputs

III (1.2) and (1.3) enter through the supplied local results. Proper Levi
comparison in the trace data uses (1.4). The common-place and return
inductions use the decrease in global rank from (1.4) and the passage to
the quasi-split inner form in (1.5) at equal dimension. Place selection,
uniqueness and the final descent require no further induction.

The interval family and `HasClasses` are hypotheses. Their application
requires the appropriate single-place transfer results and the geometry
of the product and flag indices as in I, §10, pp. 139–140. In I,
Assumption 5.2(1) imposes Conjecture 5.1 and its standard Lie algebra
analogue outside a finite set containing the ramified places, component
by component. Part (2) concerns realization of the local pair in a global
pair satisfying (1). Lemma 5.3 covers inner twists of endoscopic groups,
finite base change and connected centralizers of rational semisimple
elements, with the respective ramification, inverse-image and admissibility
enlargements. Extension and quotient by induced central tori are treated
separately preceding the lemma. The ordinary interval and class hypotheses
need their own verification, including compatibility at the original
places. The proof uses no application of I, Proposition 10.3 at an
arbitrary original set and assumes no current-group Global Theorem 1′.
