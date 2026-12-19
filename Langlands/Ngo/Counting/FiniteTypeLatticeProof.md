# Character traces for lattice quotients of finite type

`Langlands.Ngo.Counting.finiteTypeLattice_of_finiteTypeTrace` derives the
[lattice formula with compact supports](FiniteTypeLattice.md) from the
[finite type character trace formula](FiniteTypeTrace.md), following
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1, pp. 138–140
(Hypothesis 8.1.9 and Proposition 8.1.13). The finite type formula is
applied once, to the descended action of \(Q\) on \(Y\); every positive
degree and the degree one clause are read off from that single
application, so both clauses use the same action and the same restricted
Frobenius operators on the character spaces of \(Y\).

`Langlands.Ngo.Counting.finiteTypeLattice` proves
`FiniteTypeLatticeStatement` itself by applying this implication to
[`finiteTypeTrace`](FiniteTypeTraceProof.md), the proof of the finite
type character trace formula.

Write \(P=G(\bar k)\), \(f=q(\bar k)\), \(c,d\) for the geometric
component maps of \(G,Q\), \(\sigma,\sigma_Q\) for geometric Frobenius
on \(P\) and \(Q(\bar k)\), and \(\tau\) for geometric Frobenius on
\(X(\bar k)\).

## The descended action and finiteness

[`latticeGroup`](LatticeGroupProof.md) shows that \(f\) is surjective
with kernel \(L(\bar k)\). [`latticeAction`](LatticeActionProof.md)
supplies an action \(b\) of \(Q\) on \(Y\) with \(\pi\) equivariant over
\(q\). The finite type formula for \(b\) (the scheme \(Y\) and the group
\(Q\) are of finite type) gives finiteness of the degree \(n\) twist
groupoids of \(b\) for all \(n>0\), and for each Frobenius-invariant
character \(\kappa\) of the component group of \(Q\) operators \(F\) on the
character spaces of \(\kappa\circ d\) restricting Frobenius, with
normalized masses equal to the alternating traces of \(F^n\).

The private lemma `project_mass` repeats the argument of the module
`Langlands.Ngo.Counting.LatticeComparisonProof`: for each \(n>0\),
[`freeQuotient`](FreeQuotientProof.md), applied to the degree \(n\)
actions with the fibre description of
[`latticeOrbit`](LatticeOrbitProof.md), pulls finiteness back to the
degree \(n\) twists of \(a\) and identifies the weighted counts of
\(\chi\) and \(\chi\circ f\). The fixed neutral kernels agree by
`fixed_neutral`: a point of \((\ker d)^{\sigma_Q^n}\) lifts through
\(f\), is corrected by a lattice element with the same component, and the
lift is unique because \(c\) is injective on \(L(\bar k)\)
([`componentLattice`](../../GroupTheory/ComponentLatticeProof.md)). Hence
`degreeMass` of \(\chi\circ f\) for \(a\) equals `degreeMass` of
\(\chi\) for \(b\) in every positive degree.

## Descent of the character

Let \(\chi:P\to K^\times\) be \(\sigma\)-invariant and trivial on
\(L(\bar k)\). Compose with \(e_K^{-1}\) to get \(\chi_0\) with values in
\(\overline{\mathbf Q}_\ell^\times\). Since \(\ker f=L(\bar k)\),
\(\chi_0\) factors as \(\chi_Q\circ f\) (`MonoidHom.liftOfSurjective`).
Every point of \(Q(\bar k)\) lifts through \(f\) and
\(f\sigma=\sigma_Q f\), so \(\chi_Q\) is \(\sigma_Q\)-invariant. By Lang
surjectivity in [`neutralPoint`](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md)
each \(x\) with \(d(x)=1\) is \(h\,\sigma_Q(h)^{-1}\), so \(\chi_Q\) is
trivial on \(\ker d\). Since \(d\) is surjective
([`pointComponents`](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md)),
\(\chi_Q=\xi\circ d\) for a character \(\xi\) of the component group of
\(Q\). It is invariant in the sense required, and
\(e_K(\xi(d(f(g))))=\chi(g)\) for every \(g\in P\).

## Positive degrees

Apply the finite type formula to \(\kappa=\xi\). For \(n>0\),
`project_mass` with the character \(\xi\circ d\) identifies its mass on
\(Y\) with the mass of \(\xi\circ d\circ f\) on \(X\). The private lemma
`mass_map` transports a normalized mass through a ring homomorphism of
coefficients: the fixed kernel order is an integer, and the identity
\(e(\mathrm{wc}(w))=\mathrm{wc}(e\circ w)\) for weighted cardinalities
comes from [`presentation`](../../CategoryTheory/GroupoidPresentationProof.md).
Since \(\chi(g)=e_K(\xi(d(f(g))))\), this gives
\[
 \texttt{degreeMass}(\chi)_n
 = e_K\Bigl(\sum_i(-1)^i\operatorname{Tr}(F_i^n)\Bigr).
\]

## Degree one

By `finiteFieldPoint` every geometric point of \(X\) is periodic under
\(\tau\), and by [`geometricStabilizer`](GeometricStabilizerProof.md)
every element fixing one has finite order.
[`twistedClass`](TwistedClassProof.md) then gives the torsion class
`cl` with value \([p]\in P_\sigma\) at \((x,p)\), and for an extension
\(\chi\) of \(\kappa\) it shows that \(p\mapsto\chi([p])\) is
\(\sigma\)-invariant with weight `classWeight cl κ`. The character
\(p\mapsto\chi([p])\) is trivial on \(L(\bar k)\) by hypothesis, so the
previous two sections apply to it; the conditions on \(\xi\) obtained
there are exactly `IsDescendedCharacter`.

`DegreeTwists k G a 1` is the twist groupoid for \(\sigma^1\) and
\(\tau^1\), while `SchemeTwists k G a` uses \(\sigma\) and \(\tau\). The
lemmas `finite_one` and `degree_one` substitute `pow_one` for both maps:
the first transfers finiteness, the second identifies
\(|(\ker c)^{\sigma^1}|\) times the weighted count in degree one with
\(|(\ker c)^{\sigma}|\) times the weighted count on `SchemeTwists`.
Combined with the degree one case of the previous section this is the
asserted formula with the torsion class weight.
