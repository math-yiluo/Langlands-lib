# Ordinary packet resolution of the first test

`KernelSpectrum.ordinaryResolution` proves `KernelSpectrum.OrdinaryResolution`.
In rational coordinates the first test \(h\) on the twisted space is an ordinary
Schwartz–Bruhat function on \(G(F)\). We reconstruct \(h\) pointwise before
conjugation in the kernel. The finite set in this reconstruction depends only
on \(h\).

## Fourier data

`exists_data` constructs `RationalSourceFourierData` for the connected
reductive group of the source. Choose a maximal split torus and a generic
cocharacter. `hasSpecialPacketCompact` gives a special vertex compact
subgroup \(K\) and the product decompositions used for Iwasawa data and
packets. Conjugate a closed linear embedding using
`rationalCompactHeightAdaptation` to adapt the height to \(K\).

For each semistandard index choose a split component of the Levi and use
`sourceQuotientHaar` for the quotient by its rational points. Centrality
gives normality. The proof keeps the equality to this chosen measure and
the special vertex property for the application of Plancherel. It takes the
Weyl comparison data and packet models at the same compact subgroup and
uses the finite index of the split valuation image.

The rational \(\Xi\) upper bound gives the square integrability estimate
with a height weight. `temperedInductionAt` supplies tempered coefficients
for the normalized inductions. The component continuity theorem
`rationalSourceComponentContinuity` implies Schwartz membership of synthesis
by `GlobalSynthesis.schwartzMembership_of_componentContinuity`.

## Finite reconstruction

`synthesis` regards \(h\) as a Harish-Chandra Schwartz function. By the
surjectivity part of `rationalSourcePlancherel` there is an invariant family
\(\psi\) with synthesis \(h\). The inverse identity from the same theorem,
together with `rationalSemistandardDensitySign`, lets
`fourierFamily_invariantSynthesis` identify \(\psi\) with the Fourier family
of \(h\). Thus the nonzero sections of this Fourier family have finite
support. Evaluating synthesis by `GlobalSynthesis.weightedSynthesis_apply`
gives
\[
 h(y)=\sum_{t\in\operatorname{supp}\psi}
       w(t.1)\,\operatorname{componentPacket}(t,\psi_t)(y),
\]
where \(w\) is `GlobalSynthesis.sourceWeight`. These are the individual
semistandard terms of ordinary Plancherel inversion, as in Waldspurger,
*La formule de Plancherel pour les groupes p-adiques*, VIII.1 (1)–(2),
p. 320. Each projection uses this weighted summand and tests visibility by
\(\psi_t\ne 0\). The Fourier identity supplies the section required by
`IsPacket`.

## Size of the index set

`small_resolution` restricts the index set to the union of these finite
supports over all tests. Continuity and a countable dense sequence in
\(G(F)\) give an injection of the tests into \(\mathbb C^{\mathbb N}\).
The union is therefore small in the universe of the field. Choose an
equivalent type in that universe and pull each finite support back along
the resulting injection into the original index set. Its restriction to
the pulled-back support is a bijection onto the original support, so
`Finset.sum_bij` preserves the pointwise formula. Every omitted index is
invisible for that test.
