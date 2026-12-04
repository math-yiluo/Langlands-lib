# Vanishing by a single centre adjunction

The module `Langlands.Global.AdelicLeviRegularizedPairingSpectralCriterion` proves
`LeviRegularizedPairingSpectralCriterionStatement`. It reduces the vanishing of a
regularized Levi integral at \(\omega=0\) to the existence of one central operator.
That operator kills one height-twisted input, and its adjoint fixes the other.

Here \(B_Q^T\) is notation for the Library's weighted Levi value, a regularized value in
the sense of `ArthurTruncation.HasRegularizedLeviTruncatedInnerProduct`. It integrates
over \(M_Q(\mathbb A)\) with a continuous compactly supported weight \(\beta\) on the
split-centre coordinates. With compatible Haar measures on
\(M_Q(\mathbb A) = A_Q \times M_Q(\mathbb A)^1\), the split-centre integral contributes
the factor \(\int\beta\), and for \(\int\beta = 1\) the value is Lapid's regularized
integral over the norm-one quotient (*On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, Clay Math. Proc. 13, 2011, §5.2, printed p. 320); the
Markdown of `AdelicLeviRegularizedTruncatedInnerProduct` gives this comparison. The
criterion allows any weight.

The criterion is a derived archimedean adjunction argument for the vanishing step of
Lapid's Proposition 5. Lapid's own argument, printed p. 323, uses the invariance of
the regularized pairing under \(G(\mathbb A_f)^1\) and the non-existence, for parameters
in general position, of invariant sesquilinear forms between the two induced
representations. Printed p. 324 applies Proposition 5 on the Levi. Here the
finite-adelic invariance is replaced by the Library's centre adjointness statement for
the archimedean enveloping centre, which is a hypothesis of the criterion.

## Statement

The data are those of the Library's centre adjointness statement
`LeviRegularizedPairingCentreAdjointStatement`. They consist of a connected
reductive \(G\) with the standard parabolic family of a maximal split torus and a
generic cocharacter, and relative root reflection data. The maximal compact \(K\) is
Iwasawa for every standard parabolic, and the restriction of real character
parameters from the minimal parabolic to the torus is bijective. The centre
adjointness statement is a hypothesis of the criterion. So are the maximality of \(K\)
and its compatibility with the positive torus in every Siegel setup. A closed matrix
realization and a smooth structure fix the meaning of automorphy. The conclusion
gives one real threshold \(c_0\), uniform in everything that follows.

Let \(Q\) be standard with Levi \(M=M_Q\). Fix a Haar measure on \(M(\mathbb A)\),
linear coordinates \(e\) on the real character space of \(Q\), and a continuous,
compactly supported weight \(\beta\). Let \(\phi,\psi\) be automorphic on
\(Q(F)U_Q(\mathbb A)\backslash G(\mathbb A)\), with \(A_M\)-central characters
\(x,y\). Fix complex parameters \(a,b\) of \(Q\) with
\[
(a+x)+\overline{(b+y)}=0 .
\]
For each standard \(R\subseteq Q\), the constant terms of \(\phi\) and \(\psi\) along
\(R\) are finite sums of polynomial orbits with labels \(s_{R,j}\), \(t_{R,j'}\), whose
degrees are bounded by a common degree bound. The relative cone exponents of all label pairs are nonzero on every
relative chamber edge \(H\) of \(R\) in \(Q\) whose projection to the \(Q\)-level is zero.
This is the nonresonance condition of the centre adjointness statement.

Write \(\phi_0=\phi\,e^{\langle a,H_Q\rangle}\) and \(\psi_0=\psi\,e^{\langle b,H_Q\rangle}\)
for the height twists (`IsIwasawaCompact.parameterTwist` for the Iwasawa height
\(H_Q\) of \(K\)). Let \(z\) be in the centre of the enveloping algebra of
\(M(\mathbb A_\infty)\), and \((s_1,s_2)\) equal \((0,1)\) or \((1,0)\). Suppose that,
acting on the infinite Levi slices \(m\mapsto\phi_0(mg)\) and evaluated at \(1\),
\(z\) multiplies \(\phi_0\) by \(s_1\) and its Hermitian adjoint \(z^*\) multiplies
\(\psi_0\) by \(s_2\). Then for every truncation parameter \(T\) with
\(\alpha(T)>c_0\) for all simple relative roots, every regularized value at
\(\omega=0\) of the Levi integral of \((\phi,\psi)\) with exponents \(x,y\) is \(0\).

## Proof

1. *Twisting.* `hasRegularizedLeviTruncatedInnerProduct_parameterTwist_iff`, from
   `AdelicLeviTwistedPairingParameterTwist`, shows the twist does not change the
   value. A regularized value for \((x,y,\phi,\psi)\) is the same as one for
   \((a+x,\,b+y,\,\phi_0,\psi_0)\). The twisted exponents satisfy the condition
   \(x_0+\overline{y_0}=0\) of the centre adjointness statement.
2. *Twisted inputs satisfy the hypotheses.* The private lemma
   `isAutomorphicOn_parameterTwist_family` proves that height twists preserve
   automorphy. It combines the Library's twist lemmas for left invariance,
   smoothness, \(K\)-finiteness, centre finiteness and moderate growth. The central
   character of \(\phi_0\) is \(a+x\), by multiplicativity of `heightPower`. The
   constant terms commute with the twist (`StandardParabolicFamily.constantTerm_parameterTwist`).
   Each label is shifted by the restriction of \(a\) or \(b\) to \(R\). The degrees stay
   the same (`HasPolynomialOrbit.parameterTwist`).
3. *Nonresonance is unchanged.* `relativeTruncatedInnerProductExponent_parameterTwists`
   proves that the shifted labels have the same relative cone exponent. The
   exponent pairs with \(H-\mathrm{pr}_Q H\). The difference \(H-\mathrm{pr}_Q H\) lies in
   the span of the coroots of \(Q\), so it has zero image in the real character dual
   of \(Q\). Every restriction of a parameter of \(Q\) therefore pairs with it to zero.
4. *One adjunction.* For \((s_1,s_2)=(0,1)\), apply the centre adjointness
   statement to \(z\) with \(z\phi_0=0\) and \(z^*\psi_0=\psi_0\). The value for
   \((\phi_0,\psi_0)\) equals the value for \((0,\psi_0)\). The latter is \(0\) by
   `leviRegularizedPairingZeroFactor`. The case \((1,0)\) has the zero on the other
   side.
5. *Transport to the standard Levi scheme.* The centre adjointness statement is
   phrased over `Standard.leviScheme`, while the criterion is phrased over the
   Levi of the family. These are the same group scheme. Two private lemmas carry the
   data across. `exists_envelopingCenter_transport` substitutes along an equality of
   group schemes and keeps the values at \(1\) of the actions of \(z\) and \(z^*\).
   `centralCharacter_standardLevi` restates the central-character hypothesis.
