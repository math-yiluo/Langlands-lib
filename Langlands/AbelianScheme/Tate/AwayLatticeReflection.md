# Integral reflection from a prime-to-\(p\) Tate lattice

The integral prime-to-\(p\) Tate group embeds in its rationalization.
For a positive integer \(n=p^k d\) with \(d\) prime to \(p\),
`integral_nsmul_injective` cancels \(d\) on the integral tower. Multiplication by
\(p^k\) is injective on each selected coordinate since that coordinate has
order dividing its prime-to-\(p\) level. At a geometric point every such
coordinate extends to the full tower since all positive multiplications are
isogenies and surjective on points over an algebraically closed field.
Restriction gives the claimed surjectivity in the prime-to-\(p\) tower.

`exists_primeToP_multiple` clears a localized Hom denominator using the
localization of the abelian Hom group. The maps from actual to localized
homomorphisms and endomorphisms are injective by torsion-freeness of the
group of actual homomorphisms. `Tate.PreservesAwayIntegralImage` says that
the rational away Tate action carries integral vectors to integral vectors
at the given point. If the localized arrow carries the
source integral Tate image into the target image at one geometric point,
the resulting actual numerator acts by multiples of its denominator \(d\)
on the integral Tate group. It therefore kills the \(d\)-torsion at that point.
On the connected locally noetherian base, `kernel_comp_eq_one_of_levelMap_eq_zero`
extends this vanishing to the scheme kernel because \(d\) is invertible on the
base. Factorization through multiplication by \(d\) gives the actual arrow.
Cancellation of the unit \(d\) in \(\mathbb Z_{(p)}\) verifies its localized
image. Applying this to a localized isomorphism and its inverse gives
`exists_iso_of_away_images`.

The argument uses the connected-base torsion detection method of
`ConnectedIntegralLatticeReflectionProof` and supplies the isomorphism
criterion for the prime-to-\(p\) normalization in Lan's thesis (2008),
Proposition 1.4.3.3.
