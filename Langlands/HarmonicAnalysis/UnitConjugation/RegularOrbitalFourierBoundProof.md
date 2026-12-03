# Harish-Chandra's regular orbital Fourier bound

`Langlands.HarmonicAnalysis.regularOrbitalFourierBound` proves
`Langlands.HarmonicAnalysis.RegularOrbitalFourierBoundStatement`. It gives a
locally integrable density for the Fourier transform of a regular orbital
distribution of \(A^\times\) on \(A\), with the density's norm times
\(\sqrt{|\eta|}\) bounded on every compact set. The algebra is any
finite-dimensional semisimple algebra over a characteristic-zero
nonarchimedean local field. The field and algebra universes are independent.
The pairing, character and Haar and quotient measures are the ones in the
statement.

The proof uses strong induction on the algebra dimension at a fixed field.
In a commutative algebra the orbit is a point. The Fourier density is the
Fourier character of that point times the quotient mass, and continuity
of the discriminant weight gives the compact bound.

In the noncommutative case the induction hypothesis first gives local
essential weighted bounds away from central nilpotent translates for all
regular sources. A nonelliptic source descends through a noncentral
idempotent to a smaller semisimple Levi. The compactly averaged constant
term transfers the smaller Fourier density, and the discriminant comparison
and the two Weyl formulas control its weighted pushforward. An elliptic
source uses a conjugation average over the central quotient. At a point off
the central nilpotent translates, this descends to a slice in a strictly
smaller semisimple centralizer. The descended distribution's Fourier transform
has compact support modulo conjugation. The smaller regular orbital bounds
therefore give the smaller invariant Fourier bound by the fixed-algebra
form of Corollary 6.2. Fourier inversion and the slice discriminant identity
transfer that bound to an ambient neighborhood.

`regularOrbitalFourierRegularity` supplies the initial locally integrable
density and its test identity. `orbitalFourierBoundFromAnnuli` extends the
essential bounds from compact Cartan annuli using the finite comparison of
normalized dilations and the scalar, central and conjugation identities.
It chooses one almost-everywhere equal density using a compact exhaustion,
which gives the pointwise compact bounds required in the target statement.
The Haar modulus used in the intermediate weight equals the residue-normalized
absolute value of the target by `absE_toReal_eq_residueNormalizedAbsoluteValue`.

This is Harish-Chandra, *Admissible invariant distributions on reductive
p-adic groups*, AMS, 1999, Theorem 6.1, printed p. 38. The nonelliptic and
elliptic branches follow Lemma 6.4 and §6.2, printed pp. 38–41. The
compactness and homogeneity argument at the center follows §7, printed
pp. 42–47, using locally integrable densities and their test pairings.
