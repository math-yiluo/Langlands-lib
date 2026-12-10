# Induction in stages for refined standard representations

The ambient group satisfies `R.IsConnectedRealPoints`, the Library's
condition for the full group of real points of a connected reductive
algebraic group. In the cuspidal data `(MA, δ, ν)`, `δ` is an irreducible
discrete series of the zero Levi `M` and `ν` is an arbitrary element of
the complexified dual of the split Lie algebra.

The refining parabolic for these data has nilradical
equal to the sum of the root spaces of `𝔞` whose roots pair negatively
with `Re ν`. The intermediate induction on its full Levi has exponent
equal to `ν` on the part of `𝔞` in the zero Levi and zero on the split
part of the refining parabolic. The exponent is imaginary there.

The intermediate Hilbert representation is expressed as a finite
orthogonal sum of irreducible tempered representations of the full
intermediate Levi \(L=M^\ell A^\ell\) on which its central split component
acts trivially. The full Levi also satisfies `IsConnectedRealPoints`,
so it is in the scope of the tempered classification used below.
Restricting a summand to the zero Levi gives the inducing representation for
normalized induction to `G`, with exponent the restriction of `ν` to the
split part of the refining parabolic.

`RefinedStandardInductionStatement` asserts that each resulting
negative-chamber induction has a unique irreducible subrepresentation.
Cuspidal data yielding the same irreducible subrepresentation are
conjugate by the maximal compact subgroup. Induction in stages gives
the generalized principal series and decomposes it into these
inductions. For every Vogan character datum with the given cuspidal data,
the principal series realizes the cohomologically induced standard module.
A bijection matches its refined standard summands with the Harish-Chandra
modules of the individual induced representations.

Each summand also has a realization as normalized induction from fine
basic data. Its parabolic lies in the refining parabolic and its
exponent agrees with the original exponent on the split part of the
refining parabolic. The exponent on the complementary split directions
inside the zero Levi is imaginary. Clozel–Delorme, *Le théorème de
Paley–Wiener invariant pour les groupes de Lie réductifs. II* (1990),
Introduction, printed p. 193, specify the scope of the full real points.
Section 2.1, printed p. 198, provides the basic inducing data for the
tempered summands on the full Levi.

Vogan, *Representations of Real Reductive Lie Groups* (1981),
Definition 4.1.3, printed p. 138, uses the right-covariance convention
of this induction. Definitions 6.6.11 and 6.6.13 and Theorems
6.6.14–6.6.15, printed pp. 418–421, give the cuspidal data, the refining
parabolic, and the relation of these inductions to his refined standard
representations.
