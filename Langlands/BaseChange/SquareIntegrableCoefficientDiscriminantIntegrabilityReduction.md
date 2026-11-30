# From the Schwartz majorant to discriminant-weighted coefficient integrability

`squareIntegrableCoefficientDiscriminantIntegrabilityReduction` proves that
`GeneralLinearSchwartzDiscriminantIntegrabilityStatement` implies
`SquareIntegrableCoefficientDiscriminantIntegrabilityStatement`, with
independent field and representation carrier universes.

In positive rank, the proof pulls the representation back to the rational
points of the general linear group scheme. The scalar torus supplies the
split component, and its rational image is the full center. The
continuous equivalence of the central quotients transports the
square-integrability hypothesis. The standard integral compact supplies
the Iwasawa factorization, simultaneous standard basis and finite Cartan
covering in `hasRapidlyDecreasingCoefficientsOn_of_squareIntegrable`.

Every rational character of \(\mathrm{GL}_n\) is a power of the
determinant. Thus an element of determinant order zero lies in the
rational common norm kernel, where the rapid decay theorem applies. For
each of the finitely many determinant orders in the window, choose a
representative of the shell whenever it is nonempty. Translating the
coefficient by this representative uses the contragredient action on its
smooth functional. The translation bounds for \(\Xi\) and \(\sigma\)
then give a constant on the shell at the exponent provided by the
Schwartz majorant. The sum of the absolute values of these constants gives
a bound on the whole window.

The function being bounded is measurable because matrix coefficients are
locally constant and the discriminant and normalized absolute value are
continuous. Multiplying the pointwise inequality by the nonnegative
inverse square root of the absolute discriminant gives the domination
used by `Integrable.mono'`. In rank zero the determinant window is empty.

The majorant is the one in Laurent Clozel, *Invariant harmonic analysis
on the Schwartz space of a reductive p-adic group* (1991), Corollary 3
to Theorem 2, printed p. 106 (PDF p. 117). Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`,
SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.
The rapid decay input is the rational form of Corollaire III.1.2 in
J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques*
(2003), printed p. 263 (PDF p. 29). Literature ID
`waldspurger-2003-plancherel`,
SHA-256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
