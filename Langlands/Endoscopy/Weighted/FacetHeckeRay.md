# A translation along the ray of a rational parabolic

This is an auxiliary construction for the adapted alcove in the proof
of Proposition 4.5 of Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées* (2009), pp. 1780–1782.
It relates the ray of a dynamic parabolic to the translations in
`FacetIwahoriHecke`.

`ApartmentTranslation.exists_lift` takes an apartment cocharacter
\(\nu\) with integral pairing \(w\) and a point \(s\) of the
multiplicative group of order \(-1\). The displacement \(l\) of
\(\nu(s)\) is \(w\) viewed over \(\mathbb Q\), by
`ApartmentTranslation.carries`. Transport fixes \(w\), so it also
fixes \(l\), and \(w\) itself gives the integral representative in the
definition of `Transport.translations`. The corresponding Iwahori–Weyl
element acts by this displacement at every position.

`Inherited.Parabolic.exists_ray` chooses a cocharacter defining the
given parabolic, using `Chart.Restricts.exists_cocharacter`. Its dynamic
parabolic represents the given subgroup, yielding the required inclusion
on rational points. Choose \(u\in F^\times\) of order one. Its powers
converge to zero since its valuation is less than one. The element
\(s\) associated to \(u^{-1}\) gives a lift as above, and its image is
inverse to the cocharacter value at \(u\).

If a root is negative on \(l\), it cannot be positive on \(c_0-v_0\).
Indeed, adaptedness would put it in the parabolic, forcing its pairing
to be nonnegative by `Inherited.Parabolic.mem_roots_iff`. A root zero
on \(c_0-v_0\) belongs to `Transport.minimalRoots`, so it vanishes on
every rational direction, including \(l\). Thus the root is strictly
negative on \(c_0-v_0\).
