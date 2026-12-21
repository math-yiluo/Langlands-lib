# Auxiliary descent at a central translate

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.2–3, pp. 301–303, use a lift of a distribution to the
auxiliary space and integrate its central translates against the inverse
character. This module gives a sufficient condition for reducing a regular
average to a transfer grouping of the kind used in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§5.4, 6.1–2,
pp. 154–155, 158–160.

## A single central coset

Let $D$ be the auxiliary datum, $j$ the regular argument, $v$ the map
from the center to the height group, and $y$ the height of the lift.
`UnitFiber` assumes that $\ker v$ is contained in the compact central
subgroup $K_C$ and the height on the hyperspecial coset has constant
value $v(z)y$ for a specified $z$. By `AuxiliaryHeight.height_mem` a
nonzero translate at $w$ forces $v(w)y=v(z)y$. Thus $z^{-1}w\in K_C$.
The evaluation belongs to the local geometric dual at its class, so
`r_atCenter_cell` also gives constancy on $zK_C$. This proves that the
singleton $\{z\}$ resolves the average, even if the integral vanishes.

## Distribution and row comparison

`Auxiliary.LiftAt` compares the central translate with $\chi(z)$ times
the transpose of the auxiliary Levi transfer at a regular argument $q$.
The dependent pair records that this equality is in the same ordinary
model with the same tests and measures. One way to verify it is to
compare finite rows. If the original coefficients are $a_i$ and the
translation has index permutation $t$ and factors $b_i$, then
`translatedRow` is $\sum_i a_i b_i [t(i)]$. Applying the linear
combination of orbital evaluations to this row gives the translated
lift by linearity, transfer on a regular evaluation and translation on
each geometric orbital evaluation. Thus equality of the translated row
with $\chi(z)$ times the auxiliary matching row suffices for `LiftAt`.

The inverse central character cancels $\chi(z)$ on applying the ordinary
weighted form. The regular row calculation `transferred_eval` then gives
the sum of the normalized auxiliary transfer terms. `raw_average` uses
`centralSum` to recover the same average from the original resolution
of the node. Applying `centralSum` again to the singleton gives the
scalar identity in `CenterExpansion`. Finally `Groups.singleton`
assigns all Lie terms to that coset with the same averaging degree.
The sum of the old fibres equals the full Lie sum, and the repeated
terms cancel the divisor by the degree.

`InducedRegular.center_of_transfer` uses the comparison for each of the
two regular data, `UnitFiber`, `LiftAt` and a grouping of the auxiliary
transfer terms. It does not assert existence of such heights or a
comparison of matching rows for arbitrary auxiliary lifts.
