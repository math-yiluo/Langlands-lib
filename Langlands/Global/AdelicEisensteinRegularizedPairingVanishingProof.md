# Lapid's Proposition 5 on Levi subgroups

The module `Langlands.Global.AdelicEisensteinRegularizedPairingVanishingProof` proves
`Langlands.Global.EisensteinRegularizedPairingVanishingStatement` as the theorem
`eisensteinRegularizedPairingVanishing`.

Let \(Q\) be a standard parabolic and \(Q_1,Q_2\subseteq Q\) standard parabolics, at least one of
them proper in \(Q\). Consider two relative Eisenstein series on \(M_Q\), induced from
square-integrable forms on \(M_{Q_1}\) and \(M_{Q_2}\) and continued meromorphically in their
parameters, with holomorphy domains \(D_1\) and \(D_2\). For imaginary parameter pairs
\((\mu_1,\mu_2)=(i e_1(y_1), i e_2(y_2))\) with \(\mu_1\in D_1\), \(\mu_2\in D_2\) and \(y\) in
general position, the regularized Levi integral of the two series is defined at \(\omega=0\) and
its value is zero. "General position" means: off a set whose trace on the locus \(Y\) of equal
ambient central parameters is closed with empty relative interior. The truncation threshold is
uniform on each compact set of parameters. The page of
`EisensteinRegularizedPairingVanishingStatement` describes the data and the conclusion in detail.

This is the Levi version of E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series*, Clay Math. Proc. 13 (2011), §6, Proposition 5, printed p. 323, in the form
used in §7, printed p. 324 (`lapid-2011-asymptotic-inner-product-truncated-eisenstein`). Lapid
states the proposition for generic complex parameters on the relative character spaces; the theorem
here covers the imaginary parameters in the supplied holomorphy domains, as the target statement
does.

## The conditional theorem

`eisensteinRegularizedPairingVanishing_of_polyExp_of_centreAdjoint` derives the statement from two
propositions:

- `RelativeTruncatedInnerProductPolyExpStatement`: formula (11) of Lapid, printed p. 321, on the
  Levi quotients. The doubly relatively truncated inner product is a polynomial exponential function
  of the truncation parameter beyond a threshold.
- `LeviRegularizedPairingCentreAdjointStatement`: at \(\omega=0\), the Hermitian adjoint on the
  centre of the enveloping algebra of \(M_Q\) passes across the weighted regularized Levi integral.

The proof has four steps.

1. `relativeEisensteinGenericAffineLabels` (module `AdelicRelativeEisensteinGenericAffineLabelsProof`)
   proves `RelativeEisensteinGenericAffineLabelsStatement`. For each standard \(R\subseteq Q\) and
   imaginary parameters in an open dense set, the constant term of each continued series along
   \(R\) is a finite sum of polynomial-orbit pieces. Their exponents are fixed affine functions
   \(\lambda\mapsto A_j\lambda+c_j\) of the parameter, which satisfy Lapid's sign condition on the
   relative fundamental coweights.
2. `relativeEisensteinExponentGeneralPosition_of_genericAffineLabels` (module
   `AdelicRelativeEisensteinExponentGeneralPositionReduction`) turns this into
   `RelativeEisensteinExponentGeneralPositionStatement`. On \(Y\) and off a further closed trace with
   dense complement, all paired exponents are nonzero on the fundamental coweights of the relative
   chambers. This is the nonvanishing used in the proof of Proposition 5, which Lapid derives from
   Proposition 4 and Lemma 6, printed pp. 321–322.
3. `eisensteinRegularizedPairingDefined_of_exponentGeneralPosition` (module
   `AdelicEisensteinRegularizedPairingDefinedReduction`) uses formula (11) and the general-position
   statement to prove `EisensteinRegularizedPairingDefinedStatement`: the regularized Levi integral has
   a value at \(\omega=0\).
   `eisensteinRegularizedPairingValueVanishing_of_exponentGeneralPosition_of_adjoint` (module
   `AdelicEisensteinRegularizedPairingValueVanishingReduction`) uses the general-position statement and
   centre adjointness to prove `EisensteinRegularizedPairingValueVanishingStatement`: every such value
   is zero.
4. `eisensteinRegularizedPairingVanishing_of_defined_of_valueVanishing` (module
   `AdelicEisensteinRegularizedPairingVanishingReduction`) combines the two. It takes the union of the
   two exceptional sets and the larger of the two thresholds on each compact parameter set.

The value-vanishing step follows Lapid's remark that the regularized integral is an invariant form
on the two induced representations. Jacquet, Lapid and Rogawski, *Periods of automorphic forms*,
J. Amer. Math. Soc. 12 (1999), §12, printed pp. 207–208, give this invariance and the vanishing
argument for Eisenstein series. The proof here uses the invariance only through one central
operator of \(M_Q\) and its adjoint. Off a closed exceptional trace that operator annihilates the
series from the proper parabolic, and its adjoint fixes the other series after a height twist.

## The theorem

`eisensteinRegularizedPairingVanishing` applies the conditional theorem to the Library's theorems
`relativeTruncatedInnerProductPolyExp` (module `AdelicRelativeTruncatedInnerProductPolyExpProof`) and
`leviRegularizedPairingCentreAdjoint` (module `AdelicLeviRegularizedPairingCentreAdjointProof`).

Provenance: derived. The proof follows Lapid's argument on the Levi \(M_Q\). Definedness passes
through formula (11) at a central twist and a central shift back to \(\omega=0\), not through a
direct evaluation of the continuation at zero. The value is computed with one central operator and
its adjoint, not with the non-existence of invariant forms. The pages of the four modules above
describe each step and its source.
