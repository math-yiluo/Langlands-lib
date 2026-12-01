# Restrictions of projection pullbacks in the cross cup

For a morphism with compatible charts, the algebra map from a selected
subtuple on the target to the intersection of the full tuple on the source
is the ordinary section pullback. It equals the composition of the
subtuple pullback with restriction to the full intersection. This is the
compatibility of `Scheme.Hom.appLE` with restriction.

The section formula gives `restrictCochain_pullFunctions`. Functoriality
of Kähler pullback gives the same identity on one-forms. In the affine
product cover each projection respects the charts by its corresponding
index projection, so both formulas apply to the front and back values
used by the cup.
