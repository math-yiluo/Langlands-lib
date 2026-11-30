# Vanishing from orthogonality of weak constant terms

`Langlands.Global.temperedWeakConstantTermVanishing` proves
`TemperedWeakConstantTermVanishingStatement` in
`Langlands.Global.AdelicTemperedVanishingReduction`. A log-square-integrable
automorphic form on the rational adelic quotient vanishes pointwise if every
standard weak constant term is orthogonal to the square-integrable induced
forms on every positive split slice. The theorem uses the given maximal compact
subgroup throughout. Its compact hypothesis is Iwasawa coverage with the
minimal parabolic of the supplied standard family.

The proof applies `adelicTemperedWeakVanishingReduction` with three inputs.
`parabolicLeviCenterRestriction` supplies finite transfer between the actual
archimedean enveloping centers. Applying
`arithmeticHarishChandraFiniteness_of_leviCenterRestriction` to the same transfer
gives fixed-data finiteness on the arithmetic quotients. The reduction uses
these results for finite normalized exponent decompositions of the ordinary
constant terms and uses center transfer for the inverse height twists.
`siegelRationalConjugateCounting` bounds the number of rational elements in
a compact set conjugated by a Siegel point by a constant times the Siegel
modulus at its torus coordinate. Together with the local weighted \(L^2\)
derivative estimate, the count yields the pointwise Siegel bounds for the
derivatives of the input form.

The reduction uses strong induction on the number of simple roots in a
standard Levi index. A nonzero weak term gives a nonzero split-component
eigenvector in its orbit span with unitary normalized parameter. By the
induction hypothesis the weak term of the original form at every strictly
smaller index is zero. This vanishing is the hypothesis of Delorme's Lemma
3.10(i), and the integrability step below depends on it.

The decay this vanishing gives is relative to the square root of the
minimal Siegel modulus; it is not decay of the eigenvector itself. Call the
simple roots of the index the selected roots, and fix one of them. On a weak
chamber, the eigenvector norm is at most a constant times the square root of
the minimal Siegel modulus, times a polynomial in an upper bound for all
simple-root logarithms, times an exponential gain in the fixed root
logarithm. Each orbit vector is a group-algebra operator applied to the
ordinary constant term. Because the weak term at the index without the fixed
root vanishes, the ordinary constant term there has only strictly subunitary
normalized exponents. Along the ray of the fixed root this gives the
exponential gain relative to the square-root modulus factor. The remainder,
the difference from the ordinary constant term along the maximal parabolic
omitting the fixed root, has an exponential gain with the same modulus
factor. Suppose the complementary logarithms are bounded above. Then the
largest of zero and the selected logarithms absorbs every inverse power of
one plus the logarithmic height, and the square root of the minimal Siegel
modulus remains as a factor.

On the Levi chamber, the positive Levi coordinate is lifted to the ambient
torus and corrected by a positive split-component element so that the
complementary logarithms are bounded. The Siegel modulus factors across this
correction. The norm of the eigencharacter at the correction is the square
root of its modulus, so the split shift cancels its own square-root modulus
factor. What remains is the square root of the Levi modulus at the norm-one
point, with every inverse power of the Levi logarithmic root size. After
squaring, the Levi Siegel integral bound gives square integrability on the
norm-one Levi slice times the compact subgroup. A closed matrix embedding of
size zero is handled by the subsingleton ambient group and finiteness of the
norm-one quotient measure. The inverse height twist then belongs to the
square-integrable induced space and gives a one-term height expansion of the
eigenvector.

The orthogonality of the weak term passes to its split orbit span. On each
positive split slice, the height expansion gives an induced test form that
matches the eigenvector there. Its pairing is the integral of the absolute
square. Continuity and full support give pointwise vanishing on the slice, and
radical invariance and Iwasawa coverage give vanishing at every point. This
contradicts the chosen nonzero eigenvector. At the top index the weak term is
the original form, since its split-center character is unitary.

The result is Lemma 3.10(ii) of P. Delorme, *On the spectral theorem of
Langlands*, Advances in Mathematics 426 (2023), 109107, published PDF
pp. 15–16. The chamber analysis uses the exponent and constant-term arguments
of §3, and the counting bound is the multiplicity form of Lemma 2.1(i).
