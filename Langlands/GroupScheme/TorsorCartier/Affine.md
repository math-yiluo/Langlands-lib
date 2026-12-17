# Patching properties for affine schemes

Fix a span $U\leftarrow K\rightarrow D$ over $S$. The two predicates in
`FppfTorsor.Cartier` isolate the scheme constructions used when patching
torsors. They impose no special conditions on the span itself.

* `AffineObjects i j` asks for effective gluing of flat affine schemes over
  the two pieces. An identification of their restrictions is encoded by a
  scheme $W$ over $K$ and two Cartesian squares exhibiting it as both
  restrictions. The output is a flat affine $X$ over $S$, with Cartesian
  maps from the two given schemes whose composites from $W$ agree.
* `AffineArrows i j` asks for unique gluing of maps into an affine $Y$ over
  $S$ from a flat affine $X$ over $S$. The schemes over the two pieces and
  $K$ are arbitrary Cartesian models for the restrictions of $X$. For maps
  from the first two models to $Y$ over $S$ that agree on the third, there
  is a unique map $X\to Y$ over $S$ inducing the given maps.

These properties are derived from the shape of `FppfTorsor.Patch` and
`restrictPatch`. For an affine group, `FppfTorsor.affine` makes the
underlying flat schemes eligible for object gluing. The action has source
$G\times_S X$, which is again flat affine over $S$ for flat affine $G$ and
$X$. This accounts for the source conditions in arrow gluing. Neither
predicate requires that the coordinate algebras be finite as modules.
