# Unramified root data from splitting of the diagram torus

`DiagramTransferRoots.UnitData` collects the root conditions used in the
hyperspecial comparison. Each character is trivial on units, and the
group and Lie denominators are units. Compare the unramified choices of
Mœglin–Waldspurger I.6.3, p. 164, and the symmetric-root restriction in
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, p. 7.

For a torus split over the maximal unramified extension and over a
normal splitting field $K$, `inertia_fixes_character` compares the two
character lattices inside the lattice over the separable closure. Base
change on a split torus is bijective on characters. An inertia element
restricts to the identity on the maximal unramified extension, so by
compatibility of Galois action with extension, it also fixes every
character over $K$. The argument allows ramification in $K$.

In particular, inertia fixes the field of each norm character pointwise.
Regularity of the group diagram forces a root reversal to act by a
nonidentity involution there, excluding all inertia reversals.
Under the local hypotheses of `transferRoots` and the prime-to-residue-
characteristic period condition, `unitData_iff` identifies absence of
inertia reversals with `UnitData`. It uses the exact ramification
criterion for the tame extensions of the quadratic characters and the
unit estimates for the adapted denominators. Thus `unitData_of_unramified`
supplies the three root hypotheses of `normalized_of_frobenius` when
the torus splits over the maximal unramified extension.
