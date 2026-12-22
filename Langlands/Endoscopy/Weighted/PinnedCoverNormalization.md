# Common root normalization at the representatives of the cover integrals

`PinnedAlignment.IntegralFamily` fixes the projection on Lie algebras,
heights, quotient measures, and integral expansion for the comparison
in Waldspurger §5.4, (5)–(6). `integralFamily` constructs it from the
exponential decomposition, comparison of the regular presentation,
twist and orbit charts, Jordan points with level compatibility,
standard original stabilizer measures, and evaluation of the original
distributions. The standard normalization gives agreement of chart
volumes. The covering projection, reduction, torus measures and closed
orbit theorems then give the integral expansion for all the chosen
charts at once.

Fix a twist $y$, a class $x$, a refining orbit index $c$ and a face.
`at_representative` uses the transporter $a$ selected by $c$. It
identifies the covering image of the class with the projection of the
original vector acted on by the image of $a^{-1}$. Reading the vector
of the integral back through the face embedding gives the pinned image
of $a^{-1}\cdot X_{\rm sc}$. At this same vector it proves
$$
\Delta(\gamma,\phi(y,x))\,\omega(a)
   = \kappa_y \Delta_y(\bar Y,a^{-1}\cdot X_{\rm sc}).
$$
Here the group factor is `ClassDescent.factor` and the Lie factor is
the pinned orbit's `rationalFactor`. `term` sums the comparison over
the faces and refining indices, with the component index on the group
side. The multiplier of `PinnedAlignment.aligned` depends on the twist
alone.

`CommonPinning` asks for matching in the common root chart, a change of
Lie pinning and membership of the two base points in the extension
cosets. The cover root calculation and character transport identify
the two Lie base values. The extensions are trivial on the cosets, so
`relative` identifies the absolute multiplier with the corrected
relative constant. `one_at_reference` evaluates it at a pinning with
`MatchedPinning.UnramifiedData`.

For comparison with a single such reference, `normalized_factor` and
`normalized_groups` use equality of relative constants with the
reference, respectively for the given twist and for every twist. These
equalities and the common pinning data are hypotheses. The first
conclusion evaluates the Lie factor at the vector read from the
integral. The second gives the grouping with the unscaled Lie rows.
