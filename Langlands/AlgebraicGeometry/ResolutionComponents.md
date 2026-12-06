# Resolution from integral components

`SmoothLocusResolution.ofIntegral` reduces the construction of a resolution
for a finite-type scheme over a field to the construction for integral schemes.
It uses the fact that the local rings at smooth points are domains as an
explicit hypothesis.

The spectrum of a domain is irreducible. The image of the spectrum of the
local ring at a smooth point contains the generic point of every irreducible
component through that point. The closure of this image is irreducible, so
maximality forces such components to coincide. The complement of the other
components is therefore an open neighborhood of every smooth point on the
chosen component.

The vanishing ideal of each irreducible component gives it an integral closed
subscheme structure. For every component that meets the smooth locus, the
intersection of that locus with the complement of the other components is an
open subscheme of the original scheme. The component inclusion restricts to
an isomorphism there because it is a surjective closed immersion into a reduced
scheme. This open is nonempty and its inverse image is dense in the integral
component. The resolution of that component is thus an isomorphism with dense
inverse image over the open.

The resolution of the original scheme is the finite coproduct of these
component resolutions, with each map composed with its closed immersion.
The coproduct is smooth over the field and the map to the original scheme
is proper. Each of the open neighborhoods just described meets only its own
summand, and they cover the smooth locus. This gives the isomorphism over the
smooth locus, and density on each summand gives density on the coproduct.
If the smooth locus is empty, the coproduct is empty.
