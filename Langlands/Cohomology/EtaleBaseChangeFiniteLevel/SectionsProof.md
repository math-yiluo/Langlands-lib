# Sections killed by a sheaf map descend to finite level

`baseChangeSectionsFiniteLevel` proves `BaseChangeSectionsFiniteLevelStatement`
at its published universe `u`. For a sheaf morphism `φ : B ⟶ C` and a global
section `s` killed by `π^* φ`, it gives a finite intermediate field `E` and a
section at `E` killed by `u_E^* φ` whose image under the specified section
pullback and coefficient comparison is `s`.

`exists_levelSection` first proves descent of an arbitrary global section.
It uses the cofiltered limit of the finite étale base changes and applies
`AlgebraicGeometry.Etale.exists_pullSection_eq_of_isLimit` to the underlying
abelian sheaf lifted to universe `u + 1`. The comparison `liftInverseImageComparison`
is used on the inverse image at the limit. The section returned by continuity
is a section over the finite étale object. `stageSections` transports it to
ordinary global sections at that level. The unit and restriction formulas in
`SectionsComparison` identify its image with `s` under the exact map in the
statement, including `levelCoefficientIso`.

To handle `φ`, the proof uses preservation of kernels by inverse image and
by global sections. The section `s` is the image of a global section of
`π^* (kernel φ)`. Descend this global section by `exists_levelSection` and
apply the finite-level pullback of the kernel inclusion. The kernel condition
gives the vanishing at that level. Naturality of section pullback and the
composition and equality isomorphisms gives the stated equality at the limit.

## Source

SGA 4, Tome 2, Exposé VII, Théorème 5.7 and Corollaire 5.8, printed pp. 361–362
(PDF pp. 363–364), give cohomological continuity for a cofiltered system of
quasi-compact quasi-separated schemes with affine transition maps. The proof
uses degree-zero surjectivity through the finite étale specialization of
section continuity, with the kernel sheaf as coefficients.

Registered scan `sga4-1972-tome2-verdier-v-original-scan`, SHA-256
`7c5b8cef5a99d22785501eead8353641064f858c51ce361b00b310b2bcc46585`.
