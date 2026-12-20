# Geometric comparison for the auxiliary extension

`Langlands.GroupScheme.Loop.torusQuotientComponents` proves
`TorusQuotientComponentsStatement`, following the geometric argument of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 3.9.5 and Corollary
3.9.6, p. 52. Write $H\to G\to C$ for the smooth exact sequence on the disc.

* The power series ring is complete at its maximal ideal, hence Henselian.
  Its residue field is algebraically closed. By
  `RelativeTorus.IsTorus.isSplitTorus_of_henselian` the torus $C$ splits.
  In particular it is affine. The projection $G\to C$ exhibits $C$ as the
  homogeneous quotient by $H$, since two points have the same image precisely
  when their ratio is in $H$. Thus
  `mapGroupOfTwists_isClosedImmersionOnAffines_of_affine` and
  `geometricClosedEmbedding` give a closed embedding on geometric points.
* To see that the geometric Grassmannian of $C$ is discrete, work over an
  algebraically closed extension $L/K$. Write each coordinate of a loop as a
  power of the parameter times a unit of $L[[t]]$. A $K$-endomorphism of $L$
  fixes the power of the parameter, so the ratio of the transformed coordinate
  to the original one is integral and invertible. By naturality of the split
  coordinates and the coset comparison every such endomorphism fixes the loop
  class. `FixedOnClosedFields.constantOnDomains` now gives constancy over
  domains. The finite type stages supplied by `smoothAffineGrassmannianFiniteType`
  have only finitely many field points, which gives discreteness by
  `geometricTopology_spec`.
* Every integral point of $C$ lifts to $G$. Pull back the smooth surjection
  along the point, take a rational point of the nonempty special fibre, and
  lift it to a section by Hensel's lemma. On Picard points, change of group
  is a homomorphism by surjectivity of `picardLoop` and its compatibility with
  change of group. Its image from $H$ is the kernel of the map to the Picard
  group of $C$. Indeed, a loop of $G$ in this kernel projects to an integral
  point by `picardLoop_ker`. Dividing by an integral lift gives a loop from
  $H$ representing the same class. The reverse inclusion follows from
  exactness on the punctured disc. Discreteness and continuity make the image
  open.
* The identity component of the target lies in this open and closed image.
  Its preimage is preconnected by the embedding property and contains the
  identity, so only the identity component of the source maps to it. This
  gives the injection on components. Finally, `neutralComponents` gives
  surjectivity on components from the relative identity component. Composing
  and using `mapGroupOfTwists_comp` proves the asserted equality of images.
