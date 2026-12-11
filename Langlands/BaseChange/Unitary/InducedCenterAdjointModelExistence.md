# Adjoint models of unramified groups with induced centre

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.InducedCenterAdjointModelExistence`
and does not prove it.

## Statement

Let `M : RationalBorelModel k B` be a rational Borel model of an unramified connected reductive
group \(G\) over the nonarchimedean local field \(k\) (see
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)). If `M` has induced
centre (`M.HasInducedCenter`: the scheme-theoretic centre \(Z\) of \(G\) is an induced torus),
then there are

- a locally compact topological group `A` in the same universe, with `BA : BorelData A`,
- a rational Borel model `MA : RationalBorelModel k BA`,
- torus coordinates `TA : TorusCoordinates BA` and root data `RA : RootData TA`,

such that there is an `AdjointComparison M MA` (the fppf quotient \(G\to G/Z\) by the induced
central torus, which is the adjoint quotient, compatible with the maximal tori, the Borel
subgroups, their unipotent radicals, the point tori and their integral levels, together with
the derived subgroup and the cocentre of \(G\)) and a `RationalRootModel MA RA` (a maximal split
torus of \(G/Z\) in the chosen maximal torus, the relative roots with their multiplicities,
and an opposite Borel subgroup whose relative roots are the negatives of those of the chosen
Borel subgroup).

The two conclusions are stated together because the opposite Borel subgroup recorded in a
`RationalRootModel` is part of the chosen data `BA`: a root model does not exist for an
arbitrary `BorelData`, but it does for the `BorelData` built from the adjoint group with its
standard choices.

## Source

Labesse, *Fonctions élémentaires et lemme fondamental pour le changement de base stable*,
Duke Math. J. 61 (1990), §5, p. 525: a group \(G\) is called *of adjoint type* when
\(G(F)\to G_{\mathrm{ad}}(F)\) is surjective, and for such groups the unitary unramified
principal series of a standard Levi subgroup is irreducible by Keys' theorem. For a group with
induced centre \(Z\), the quotient \(G\to G/Z=G_{\mathrm{ad}}\) is surjective on \(k\)-points
because \(H^1(k,Z)=0\) (Hilbert 90 and Shapiro's lemma), which is how the adjoint group enters
the irreducibility argument. Li, *Some results on the unramified principal series of p-adic
groups*, Math. Ann. 292 (1992), Corollary 2.6, p. 754 (PDF p. 8), records Keys' theorem in the
form used on the adjoint side: for a semisimple group of adjoint type the unitary unramified
principal series is irreducible.

The statement packages the standard structure theory of this quotient: existence of the adjoint
quotient by the centre, images of the maximal torus and Borel subgroup, the isomorphism on
unipotent radicals, the maximal split torus and relative roots of the quotient, and an opposite
Borel subgroup. The integral level is preserved because the induced torus \(Z\) extends to a
torus over the ring of integers with trivial \(H^1\) (Lang's theorem on the special fibre), so
the integral points of the maximal torus of \(G\) map onto those of \(G/Z\).
