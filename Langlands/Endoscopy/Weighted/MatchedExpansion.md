# A matched expansion on one twist

`Unramified.MatchedExpansion` packages the local data for the passage
from (5) to (6) of Waldspurger, *Le lemme fondamental pondéré tordu*,
§5.4, p. 154. The field has characteristic zero and lies in `Type`.
For a surviving twist and its rational Levi refinement the data consist of

* a `MatchedPinning` for the transfer roots at the base,
* the abelianization, rational lifts and dual character diagram, including
  the parameter for the character of the source extension,
* choices of source and target origins on which the lifts are one,
* an equivariant realization of the simply connected Lie points and an
  `OrbitExpansion` of the matching group elements with common central shift,
* a projection to the adjoint geometric space respecting the left action,
  the centralizer and the base pinning, and the prescription `ReadsPinned`
  of the adjoint factor there.

These data are inputs to the comparison. In particular, the adjoint
prescription uses the root unit and inverse pairing at transported pinnings.
It does not involve a Lie row or a weight.

`transporter` first obtains a geometric transporter for the projected
representative from the expansion, then translates it by a lift of the
inverse of the rational transporter for the refined class. The center acts
trivially at the base by `AbelianLift.center`, so this gives a transporter
to a rational point. `factors` applies `ClassDescent.factors_at` when the
ambient character restricts to the given Levi character, the neutral
subgroups obey the conjugation law, and the row factors and multipliers
are evaluated in these coordinates. The resulting equality is

$$
 \Delta(\delta,\varphi(y,X))\,\omega(a)
 = m_y\,\Delta_{\rm Lie}(\bar Y,a^{-1}X_{\rm sc}a)
$$

in the convention of `scOrbitPoint`, on every Levi face.

`scalar` uses the two base points, with both extension values as in
`MatchedPinning.multiplier_eq`. `Normalized` asks for membership in the
two chosen cosets and triviality of the relative constant. The character
diagram gives the character restriction, so `multiplier_of_mem` removes
the two extension values and `scalar_one` follows. The calculation of
the relative constant retains the type 3 correction of the errata, §2.
