# The displacement of an apartment cocharacter

`ApartmentTranslation.carries` computes the action of a rational value
of an apartment cocharacter on the geometric filtration. This is an
auxiliary calculation for the translation in Waldspurger, *Endoscopie
et changement de caractéristique, intégrales orbitales pondérées* (2009),
Proposition 4.5, pp. 1780–1782. It follows from `Chart.InApartment` and
the sign conventions of `Chart.Carries`.

Suppose that the cocharacter \(\nu\) pairs with characters according
to \(w\). For \(s\in\mathbb G_m(F)\), let \(r\) be the normalized
order of its value in \(F^\times\). Then \(\nu(s)\) carries \(v\) to
\(v+l\) with \(l(\chi)=-w(\chi)r\), for every rational apartment point
\(v\).

First extend the rational points to the separable closure.
`ApartmentTranslation.geometric_map` gives naturality for rational group
morphisms, and `ApartmentTranslation.geometric_power` computes the value
of a power character after extension. Together they identify the
value on \(\chi\) with the image of \(s^{w(\chi)}\). Its order is
\(w(\chi)r\). For rational characters of the group, `Chart.character_point`
identifies this value with evaluation on \(\nu(s)\). The negative order
is precisely the required valuation height.

In the chart expansion the adjoint action leaves the toral coordinate
fixed. It multiplies each root coordinate by the character value just
computed. The order of that coordinate and the lower bound
\(d-(v+l)(\alpha)\) both change by \(-l(\alpha)\), which proves the
equivalence of the split bounds at each depth \(d\).
