# Regular elliptic triples and regular support at one place

`IsRegularRational` tests the separability of the reduced characteristic
polynomial of a rational similitude over the CM field \(K\). In a splitting
chart the reduced characteristic polynomial becomes the matrix characteristic
polynomial. This gives the regular semisimplicity test on the matrix factors
of the similitude group. Rational conjugacy preserves the polynomial, so
`frobeniusRegularEllipticClasses` restricts `frobeniusEllipticClasses` to the
regular classes of the actual Frobenius extension.

`HasRegularAwaySupportAt` evaluates a prime-to-\(p\) point at the auxiliary
rational prime \(q_0\ne p\), and `HasRegularFiniteSupportAt` evaluates a finite
adelic point at \(q_0\). In each case a nonzero test value requires
`KottwitzLocal.IsRegularAtPlace` at the selected place \(w\) of \(K\) and
the selected unramified chart. The Hecke support condition `HasRegularSupportAt`
in `HarrisTaylorCMKottwitzRegularSupport` tests regularity throughout each
double coset with nonzero coefficient. These predicates use no measures.

`HasMatchingAwayComponents` gives conjugacy over the algebraic closure of
the completion at \(q_0\), hence equality of the characteristic polynomials
in the corresponding geometric factor. The polynomial of the rational entry
there is the image of its reduced characteristic polynomial over \(K\).
Separability at \(w\) implies separability over \(K\), so a nonzero ordinary
orbital integral of a regularly supported test can only contribute from a
regular rational entry. The passage from one completion to every geometric
chart at another prime is the content of
`KottwitzLocal.RegularAtPlaceRationalStatement`.

The matching condition is condition (a) of Kottwitz's *On the
\(\ell\)-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), (5.1), pp. 661–662. The regular triple index is
the restriction of the elliptic triple index in Kottwitz's *Points on some
Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992),
§19, (19.2)–(19.5), pp. 441–442. It supplies the index for the
regular-support form of `HarrisKottwitzPointCountStatement`.
