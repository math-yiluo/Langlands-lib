# Changing the carrier universe of irreducible ℓ-adic Galois classes

Fix a nonarchimedean local field `K`, a separable closure `Ω`, and a prime `ℓ`.
`ladicCarrierEquiv K Ω ℓ n` is an equivalence of the irreducible ℓ-adic
Galois classes of positive rank `n` in any two carrier universes. The field,
separable closure and coefficient field `PadicAlgCl ℓ` are the same on both sides.

For every representative, `exists_finiteRepresentation_equiv` gives an
intertwining isomorphism to a copy on the finite coordinate space
`ULift (Fin n → PadicAlgCl ℓ)` in the destination universe. The invariance
lemmas of `HenniartLadicTransport` transport continuity, the finite coefficient
certificate, and irreducibility along that isomorphism. Rank is preserved by the
underlying linear equivalence. Two choices of copy for equivalent representatives
are equivalent by composition, which gives a map on the genuine isomorphism
quotient. The construction with the universes exchanged is inverse on classes.
`ladicCarrierEquiv_rep_iff` characterizes the image by an actual invertible
intertwiner between given representatives.

`ladicCarrierEquiv_unramifiedTwist` uses the same intertwiner on a pair of
representatives after twisting both by a common scalar character. It identifies
the induced action on classes for every continuous unramified character in
`ladicUnramifiedCharacters`.

For any coefficient embedding `ι : PadicAlgCl ℓ →+* ℂ`,
`ladicHasSwan_carrierEquiv_iff` preserves and reflects `LadicHasSwan`.
An intertwiner of ℓ-adic representatives restricts along the local Weil
projection and extends through `ι` to a complex Weil intertwiner.
`weilCarrierEquiv` sends the original continuous irreducible Weil witness to
the class of that transported representative, and its Swan exponent is
preserved by `hasWeilSwan_weilCarrierEquiv_iff`. Applying this argument with
the universes exchanged gives the converse. This comparison uses the Weil
witness in the Swan predicate at the supplied embedding. It applies to every
natural exponent, including zero, and every prime `ℓ`.
`ladicSwanCarrierEquiv` restricts the class equivalence to fixed Swan exponent.

`laumonLadicTwistBijection_of_carrierUniverse` transfers the proposition
`LaumonLadicTwistBijectionStatement` between carrier universes over the
same finite fields. It conjugates a bijection in ranks `k + 1` and
`k + s + 1` by the two fixed-Swan equivalences. The twist equation and
the source Swan witness transfer by equivariance and preservation of the
Swan predicate.

The carrier comparison is derived from finite coordinates and genuine
intertwiners on the Library's class quotients. The original sources give
the representation and transform conventions used by the quotients.

- Gérard Laumon, *Transformation de Fourier, constantes d'équations
  fonctionnelles et conjecture de Weil* (1987), `laumon-1987-fourier-weil`.
  Sections (2.1.2) and (2.1.2.1), p. 152, give the continuous
  finite-coefficient modules and their rank. Théorème (2.4.3)(i) b)–c),
  p. 163, gives the Fourier rank and Swan formulas and the equivalence.
- Guy Henniart, *La conjecture de Langlands locale numérique pour GL(n)*
  (1988), `henniart-1988-numerical`, §§4.1–4.3, pp. 509–510, uses these
  representations, their unramified twists and the Fourier formulas in
  the numerical count.
