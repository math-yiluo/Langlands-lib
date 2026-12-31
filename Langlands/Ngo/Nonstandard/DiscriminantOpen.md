# The universal discriminant open

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.7.1 and 8.6.6, uses transversality of sections away from prescribed jets. This module gives the relative open for testing the discriminant at a single point of a varying section on a smooth curve. It works with the discriminant of `CameralChartData` and any affine scheme representing the space of twisted sections.

On the product of the curve with this parameter scheme, `discriminantFamily` evaluates the universal section in a line frame and applies the discriminant. Naturality follows from chart functoriality. The weight law gives the transformation by the frame ratio raised to the number of discriminant factors. Applying `FramedSimple.locus` along the projection to the parameters defines `simpleLocus`.

For a field-valued point lying over a parameter $b$, `mem_simpleLocus` identifies membership with `SimpleAt` for the section attached to $b$ at the projected point of the curve. The framed arc criterion gives a power series arc through the point with constant parameter and discriminant order less than two. The pullback square for the family lifts this arc to the fibre over $b$. Conversely, composing a fibre arc with the map to the universal family gives a relative arc. In both directions `restrict_value` identifies the framed values by the definition of evaluation.
