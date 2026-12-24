# The forward square for Levi norms

`Langlands.Endoscopy.MW.LeviNormStatement` is the coordinate step in the
correspondence assertion of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.3.3, p. 60, with the domain of $D$ from I.1.8,
pp. 11–12. It works in characteristic zero. The four groups are affine over
$F$. Write $M,G$ for the source groups and $J,H$ for the endoscopic groups.
The norms $n$ for $(M,J)$ and $N$ for $(G,H)$ are geometric `NormChart`s with
Weyl compatibility, as in `SimultaneousTransfer.GeometricNorm`.

## Inputs

`LeviNorm.Inclusion` consists of $i:M\to G$ and $z\in G(F)$ carrying the Levi
twist $\beta$ to $\operatorname{Int}(z)\alpha$ on the image. Its rational map
and geometric map are both $p\mapsto i(p)z$ over the respective fields.
`LeviSpace.normInclusion` obtains this data from a rational Levi space.
The analogous inclusion for $J,H$ can be fixed while the source varies.
The coordinate calculation needs only the morphisms and their twist identities.

`LeviNorm.Aligned` identifies the source and target tori on geometric points
by multiplicative equivalences $s,r$ with $r\xi_n=\xi_N s$. The two torus
inclusions agree with these maps up to conjugation by $x,y$ respectively.
Under the twisted inclusions the origins must then be the corresponding
conjugates of the ambient origins translated by $u,\xi_N(u)$ for the same $u$.
These are conditions on the tori and origins. Constructing such charts from
endoscopic data is a separate geometric problem.

## Conclusions

* If $p$ corresponds to $\delta$ in the Levi, the inclusions carry the two
  points to corresponding points. The whole ambient class image of the
  included $\delta$ is the twisted orbit of the included $p$. This is a
  statement about geometric point sets, using the graph `NormChart.Related`
  of the semisimple correspondence, as in `TwistedTransferFactor.Norm`.
* Both inclusions commute with each coefficient automorphism $\sigma$. If
  $\sigma$ carries the Levi torus diagram to itself in the sense of
  `TwistedTransferFactor.CarriesDiagram`, it transports each Levi class image
  onto the image at $\sigma\delta$. It does the same for the ambient image
  above every $\delta$ with a Levi match. In particular if the Levi diagram
  descends (`LeviNorm.Descends`) and $\delta$ is rational, the two matching
  geometric classes are invariant in the sense of `SimultaneousTransfer.InvariantClass`.
  This assertion requires no rational point in the matching class.
* Rational norm fibers map into ambient norm fibers. `LeviNorm.D` uses the
  rational norm fiber and strong regularity of its source point in the
  corresponding group. Thus on the common strongly regular locus a Levi pair
  in $D$ maps to an ambient pair in $D$. In using norm fibers to represent
  semisimple matching, the domain characterization is the one in
  `TwistedTransferFactor.GeometricNormStatement`.

The ambient regularity qualification is essential. For the identity datum of
the standard Levi of type $(2,1)$ in $\mathrm{GL}_3$, $\operatorname{diag}(1,2,2)$
has a diagonal centralizer in the Levi and a noncommutative centralizer in the
ambient group. Likewise the ambient conjugacy of $\operatorname{diag}(1,2,3)$
and $\operatorname{diag}(1,3,2)$ does not give conjugacy by the Levi normalizer.
These are the two tests in `MW.BlockCorrespondence`. Neither unrestricted
normalizer descent nor preservation of relevance follows from the forward
square alone.
