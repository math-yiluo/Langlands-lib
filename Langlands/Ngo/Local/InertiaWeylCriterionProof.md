# Proof of the Weyl criterion on characters

`inertiaWeylCriterion` proves `InertiaWeylCriterionStatement`, the
lattice comparison extracted from Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §3.9, proof of Proposition
3.9.2, p. 53. The argument takes place over an algebraically closed field
$K$.

Write $B$ for the image of $(Y_D)_I\to(Y_E)_I$. The geometric point
part of `imageDual` extends characters along an injection, since the
kernel condition is then automatic. Applied to $B\hookrightarrow(Y_E)_I$,
this and `coinvariantDualEquiv` show that a character of $B$ pulls back
on $Y_D$ to the restriction of an inertia-fixed character of $Y_E$.
Conversely, such a character descends to $(Y_E)_I$, and restriction to
$B$ gives the desired factorization. Uniqueness follows from surjectivity
of $Y_D\to B$. This is `inertiaImage_iff_fixed_extension`.

For any extension $\eta$ of $\kappa$ along $f$, the two characters agree
on corresponding coroots. Thus the Weyl isomorphism takes the generators
of `dualRootWeyl D κ` onto the generators of `dualRootWeyl E η`.
`map_dualRootWeyl` obtains equality of the subgroups by taking closures
in the group-theoretic sense.

By `dualWeylStabilizer` applied to the auxiliary datum $E$, fixedness of
$\eta$ amounts to containment of the inertia image in `dualRootWeyl E η`.
Inversion permutes the inertia elements, so the inverse in `IsWeylAction`
does not affect this test. Transporting the containment back gives exactly
the criterion for $\kappa$. Finally, the injection $f$ guarantees that
at least one extension exists. Therefore the containment is equivalent
to the existence of a fixed extension, as required.
