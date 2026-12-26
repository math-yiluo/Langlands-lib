# Finiteness by passage to idèle classes

`SplittingFiniteness.finiteness` proves `SplittingFiniteness.Statement`.
The proof follows the argument around (1) of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.5,
pp. 1235–1236, and the use of $(*)$ in X.7.6, pp. 1236–1237.

## Finite ambiguity

By `WeilAbelianization.descend`, the restriction $\chi_z$ of each
parameter to the splitting kernel $H_E$ factors uniquely through
$q_E:H_E\to C_E$. Write $\rho_z$ for the continuous character so
obtained, with values in the first dual torus quotient. This quotient
is Hausdorff by `TwistedTerms.neutralClosed`. For a place outside the
exceptional set, lift the class of any local unit along the surjection
$q_E$. Its sharp value is trivial by the ramification condition, so
`DualTwist.sharp_injective` gives triviality of $\rho_z$ there.

When there is a bounded parameter, choose one such $b$. At every
$w\in H_E$, the ratio $\chi_z(w)/\chi_b(w)$ lies in $\widehat U$ and
has trivial image under $1-\widehat\theta$ because the two prescribed
values of $a(w)$ coincide. `DualTwist.mem_ambiguity` puts the ratio
in the image of $Z(\widehat M)^{\widehat\theta}$, which is finite by
`DualTwist.finite_image`. Surjectivity gives the same bound on
$\rho_z/\rho_b$. The ratio is continuous and is trivial on local
units outside the finite union of the fibres above $V$.

`CharacterFiniteness.family_finite` now gives only finitely many
possibilities for $\rho_z$. Pullback recovers $\chi_z$, so its image
is finite as well. An empty family has empty image.

## Detection and localization

Suppose two central parameters have the same localization and their
sharp values agree on every lift of every local idèle outside the
exceptional set. The injection into the sharp centre and surjectivity
of $q_E$ give equality of the descended characters on those idèles.
Their equalizer is closed in $C_E$. Its preimage in the idèles contains
the principal idèles and every single local factor outside the finite
set. By `Global.IdeleDensity.eq_top_of_isClosed` it is the full group.
This proves equality of the restrictions. `WeilLocalization.localization`
then proves equality of the classes. Taking the contrapositive gives
the stated distinguishing place.

Finally apply the finiteness criterion of `WeilLocalization.localization`
to the underlying set of two-term classes of any bounded subfamily.
Its restriction image is finite by the first part. The remaining
condition is exactly finiteness of its localized image.
