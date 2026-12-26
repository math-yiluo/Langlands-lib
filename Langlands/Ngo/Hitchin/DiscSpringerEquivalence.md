# The modification groupoid of pairs and the Springer fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.2, Definition
3.2.2 (p. 41), specifies the characteristic of a pair on the disc and
its identification with the reference on the puncture. The gluing of
§4.15 (pp. 84–85) uses these local objects. This module derives a
comparison at a fixed coefficient algebra with the definition by sections
inside the affine Grassmannian.

Use `Coordinates` and `Fields` of the disc comparison. The reference
on the open comes from a fixed Higgs object with a chosen puncture
point. The comparison $Y$ takes the space of fields with prescribed
characteristic to the local space $D.V$ after pullback to the disc.
It is equivariant in the given group coordinates and takes the reference
value to $D.\gamma$ on the puncture. For every modification,
`pairPoint_value` thus gives the required equality for `localSection`.
The class of the framed torsor defines `springerClass` in $D$'s fibre.

The reverse comparison uses a morphism $\varphi$ out of $D.V$ with
separated target. `InvariantFibre` has three conditions. The comparison
map is monic, $\varphi$ is group invariant, and on every test scheme
over the disc the image of the comparison consists exactly of the fields
with invariant $\varphi(D.\gamma)$. This condition concerns the field
spaces alone. In particular it permits the local space to include fields
of other characteristics.

* For a framed torsor and Springer section, `Sections.invariant` gives
  the invariant equation on the entire torsor. Factor the field there
  using the image condition. Monicity and equivariance make this factor
  equivariant after changing back the group. At the frame the factor
  has the correct value by monicity and the two reference equations.
  Now `pairTransitionEquiv` recovers the transition. Changing group back
  and forth preserves the class, proving `InvariantFibre.surjective`.
* Suppose $D.V$ is separated. An arrow preserving the frame transports
  the target section to the source section by `sectionUniqueness`.
  Monicity gives equality of the original fields after transport. The
  transition is respected by injectivity of `pairTransitionEquiv`.
  Conversely any arrow respects the frame, proving `springerClass_eq_iff`.
* For affine local structure group, `framed_unique` gives uniqueness of
  the arrow. `InvariantFibre.springerEquivalence` then applies
  `discreteClasses`. Its forward map is `springerClass` by definition.

The transition arguments assume the family structure group flat and
locally of finite presentation. The equivalence is conditional on the
specified coordinates and invariant fibre comparison. It concerns one
disc at a time and makes no representability assertion.
