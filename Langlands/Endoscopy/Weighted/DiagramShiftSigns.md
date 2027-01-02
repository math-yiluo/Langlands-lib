# Signed data for the individual torsion values

This extends `DiagramAdapted` and `PinnedRootPeriod` to `RootShift`.
The explicit cases come from Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.2.2, pp. 32–33. The type
three correction keeps track of the division by two in Waldspurger's
*Errata*, §2.

The choice of characters in `DiagramNormCharacter` uses a regular
evaluation to exclude a trivial sign involution. When the twist
preserves the simple system, `exists_regular` supplies such an
evaluation over any field of characteristic zero. Take a regular fixed
cocharacter and evaluate at two after projection to the quotient torus.
Each norm exponent is an orbit length times a nonzero root pairing.
Rational powers of two with nonzero integral exponent are neither
\(1\) nor \(-1\), and the rational field embeds in the given field.
This auxiliary evaluation is independent of the transfer arguments.

Let \(K/F\) be a finite extension with its spectral norm over a
characteristic zero nonarchimedean local field of residue characteristic
\(p>2\). Given a regular evaluation over \(K\) and a dual parameter,
`signed` uses the tame extensions of the norm characters, trivial at
nonzero arguments for asymmetric indices. For the signed denominator
\(d_i\) of `DiagramDenominator`, the group denominator is \(2d_i\) in
the squared case and \(d_i\) otherwise. The Lie denominator is
\(d_i/m_i\), using the orbit multiplier at the supplied torsion value.
Thus `denominator_signed` gives \(d_i\) in the leading term.

Suppose also that \(K/F\) is normal, with a compatible embedding into
the separable closure. The ramified indices are precisely those admitting
an inertia reversal. Elsewhere the group and effective denominators are
units. `residual` applies `rootConstant_ramified` to express the leading
constant times the type three correction as the product of the
characters of the residual arguments over the inertia indices.

If the torus splits over \(K\) and over the inertia fixed field, there
are no such reversals. `unramified` proves separately that both constants
are one. No extra period hypothesis is needed for this calculation.
Under `WaldspurgerBound` at the ambient cocharacter rank and a given
dimension, the multiplier is a unit by `scale_norm_of_bound`. In this
case `unitData` also gives the unit condition on the Lie denominators.
