# Strict coordinates for transverse products

`Transverse.coordinates` uses two exponential coordinate systems on the
same product of vector spaces. In the ordinary coordinates the derivative
of the two-factor product is the sum of the two projections onto the axes.
In the reference coordinates the twisted product has three terms. On a
neighborhood of zero their arguments are $(Ax,0)$, $(0,y)$ and
$(x-Ax,0)$, so their sum is again the identity.

The strict product rule from `TwistedCoordinatesProof` adds the derivatives.
Its inverse function construction gives open partial homeomorphisms agreeing
with the products locally. For the twisted product the mixed derivative
estimate gives `MixedTranslation` by `twistedMixed`. To obtain `ChartAddition`
as well, differentiate the inverse coordinate change using its local left
inverse identity. Compose with the derivative of the product of two points
in the new coordinates. This gives addition, so the error has strict
derivative zero. Finally conjugate the ordinary product chart by the base
point. Since conjugation is a group automorphism, it leaves the multiplication
law in these coordinates unchanged.
