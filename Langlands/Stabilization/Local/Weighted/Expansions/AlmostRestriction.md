# Restriction in compatible height coordinates

The opening paragraph of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, III.2.6, printed p. 335, identifies the twisted
height image with its image in the height space of the untwisted model.
`AlmostRestrictionStatement` gives the resulting extension to almost compact
tests and invariant classes, as used in the diagram on p. 336.

`TestRestriction` supplies restriction on compact tests and their invariant
quotients. `HeightInclusion` assumes that the height at the included point
is obtained from the original height by an injection. Translation in
rational coordinates is compatible with two continuous homomorphisms,
one for each side of the point. This allows the twist on the right.

For each test the almost compact condition is a single compact open level
of bi-invariance and compact support on every height slice. The extension
is required to act by evaluation at the included point on all such tests,
and the class of the result must depend only on the almost compact class.
`Compatible` requires agreement with both original compact maps. It also
requires that the slice at $a$ be the restriction of the slice at the image
of $a$, on tests and on orbital classes. The result gives existence and
uniqueness of this pair of maps.

The invariant quotients use `sourceChart` with the same normalized orbital
integrals and Haar coordinates as on compact tests. The height embedding
and compact restriction data are inputs. Commutation with the weighted
character map $\phi$ is a further assertion in III.2.6.
