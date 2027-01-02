# The explicit factor on a frame with geometric torsion

The calculation combines the connected centralizer coroot formulas
of Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales
orbitales*, May 2006 manuscript, §3.5, pp. 30–31, with the explicit
root factors of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.2.2, pp. 32–33. The corrected convention
is that of Waldspurger's *Errata*, §2.

Work over a nonarchimedean local field of characteristic zero, with
the original and centralizer pinnings related by `OrbitMatch`. Assume
the twist preserves the chosen simple system of the original datum
in the Lie diagram. Then `reflections` constructs a reflection lift.
A regular fixed cocharacter is generic in the original torus by the
cocharacter identity of the fixed embedding. Thus the image torus
has the same centralizer as the maximal torus. The embedding square
now transports normalizer actions by `DiagramReflectionLift.ofGeometry`.

Use a geometric root chart in the frame coordinates and a normed
Galois extension inside the separable closure splitting the frame
torus. Given `Evaluations` for a frame logarithm, `shift` uses the
common torsion exponent and the product identity on this descended
chart. Such evaluations can be constructed by `OrbitMatch.evaluations`
under twisted rationality. With a lift of the original pinning and
`DiagramTwistedSupportStatement`, `centralizer` combines the reflection
lift, the signed root description and the images of the torsion values.

For a `RegularTangent` and the supplied transfer data, `root` identifies
the image of the rescaled differential for every `LieIndex` with the
corresponding root on the second side, for every last central coordinate.
The scalar tower identity for the differential and the coordinate
identity of the tangent give the hypotheses of `lieValue_split`.

For `corrected`, additionally assume ambient regularity, a finite
complete ultrametric splitting extension with continuous structure
map, the group bound on the original endoscopic group, and residue
characteristic greater than two. Require that the geometric action
preserve restricted roots, that the characters be tame, and that the
asymmetric ones be trivial on nonzero arguments. The group bound
passes to the frame torus, and restriction of Galois automorphisms
transfers the action hypothesis to the descended chart. Regularity
of the group values gives a nonzero linear product by the torus
exponential theorem. The corrected explicit term is therefore the
leading constant times the product on `LieIndex`, using the individual
root fields and Lie denominators. The leading constant is retained.
