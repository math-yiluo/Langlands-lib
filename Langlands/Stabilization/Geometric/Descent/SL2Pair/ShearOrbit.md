# The shear as a unipotent orbital distribution

Let $H$ be a global $K$-group with a specified isomorphism $e$ from the
norm-one torus times $\mathrm{SL}_2$ to its component $j$. Use trivial
central data on $H$ and a finite set $S$ containing the infinite places.
Assume `Hilbert90Statement`, `RestrictedProductStatement` and
`JordanStatement` for the ambient split product. These data give
`shearOrbit`, with representative $e(1,u_2)$ for the upper shear $u_2$.
The construction works for any choice of such $H,j,e$.

In the split product, $u=(1,u_2)$ belongs to the chosen subgroups at all
places. The formula for its localization gives unipotence there from the
same matrix test as over the number field. Apply `unipotentImage` to
`toSecond` followed by $e$. The rational representative is the image of
`modelShear`, hence is nonidentity. Its semisimple part is the identity.

In the notation of Arthur, *A stable trace formula I*, §1, pp. 15–19, and
*A stable trace formula II*, §1, p. 16, `shearIndex` belongs to `Γunip`
and is admissible. `shearDistribution` is its invariant functional in
`Dunip`, normalized by the given distribution basis. It is nonzero and
vanishes on tests supported away from the orbit.

Over $\mathbb Q$, `CentralizerStatement` excludes nontrivial central
cocharacters of the model. This transports along $e$. For a central
section, the inclusion of the neutral centralizer has a right inverse
and is a monomorphism, so is an isomorphism. Its central cocharacters
therefore stay central in the ambient component. The trivial split
component criterion applied to the identity proves ellipticity. Hence
`shearIndex` lies in `ΓellUnip`, the intersection of the elliptic and
unipotent subsets of the distribution basis.
