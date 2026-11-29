# Irreducible twisted characters span the traces of relative inductions

`twistedLeviInducedSpan` proves `TwistedLeviInducedSpanStatement` for
unnormalized smooth induction from the Levi product of \(C\) to that of
\(B\). The irreducible input has finite length as a module over its group
algebra. The proof gives the admissibility witness with
`relInduced_isAdmissible` and passes `relInduced_finiteLength` and
`relInducedSigmaIntertwiner` to `twistedDistribution_mem_of_finiteLength`.
That theorem uses additivity of twisted traces along the socle filtration
and computes each semisimple trace from its diagonal components. Each
nonzero component supplies a twisting isomorphism on an irreducible
constituent.

The subquotients provided by dévissage have carriers in
`Type (max v z)`, the universe of the induced function space. The target
`twistedSpectrum` uses `Type z`. The proof obtains second countability of
the target Levi product from its general linear factors, then uses
`exists_irreducible_smoothRep_equiv_of_separable` to realize each
irreducible subquotient in `Type z`. The equivalence \(e\) transports
admissibility and conjugates the twisting operator \(A\) to \(e A e^{-1}\).
`twistedDistribution_eq_of_equivariant` identifies their distributions
for the given Haar measure. The transported distribution belongs to
`twistedSpectrum`, so its original distribution belongs to the span
required in the dévissage step.

The argument combines finite length of parabolic induction with the trace
relations for finite-length twisted pairs. It uses the Library's socle
argument and countable realizations to express those relations directly
for distributions in the specified carrier universe.

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe
  pour \(GL_n\) en caractéristique non nulle*, Mém. SMF 124 (2011), II.5.2–II.5.5
  (printed pp. 100–104).
  Literature ID `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`.
  SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*,
  Trans. Amer. Math. Soc. 309 (1988), §§2–5 (printed pp. 216–218).
  Literature ID `rogawski-1988-twisted-trace-paley-wiener`.
  SHA-256 `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`.
