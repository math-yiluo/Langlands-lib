# Opposite root factors in the generic open cell

A normalizer point in the product of the opposite unipotent group, the
torus centralizer and the positive unipotent group belongs to the torus
centralizer. Moving the middle factor to the left uses its normalization
of the opposite unipotent group. The resulting product of the two
unipotent groups belongs to the normalizer and is the identity by
`normalizer_eq_one_of_unipotent_product`.

For \(u\in U_a\) and \(v\in U_{-a}\), take a split torus and a cocharacter
positive on \(a\). The root set is finite and spans the rational character
lattice together with the restrictions of the ambient characters. Given
opposite factor pairs, choose one \(p\) for \(v\ne 1\).
If \(u=p_1\), then \(uvp_2\) is the corresponding normalizer
representative, which acts by \(a\mapsto-a\). Membership of \(uv\) in
the open cell implies the same membership for \(uvp_2\), contradicting
the normalizer intersection. Thus \(up_1^{-1}\ne1\) and has an opposite
pair \(q\). The normalizer representatives of \(q\) and \(p\) have inverse
actions on the character lattice, so their product belongs to the
centralizer. Expanding that product gives \(uv=v'zu'\) with \(v'\in
U_{-a}\), \(z\) in the centralizer and \(u'\in U_a\).

This is the two-pair calculation of `KPApartmentData.exists_rankOne_factorization`
from Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 7.1.1(1), printed pp. 237–238 (PDF pp. 268–269), using cell
membership to ensure that the second pair exists.
