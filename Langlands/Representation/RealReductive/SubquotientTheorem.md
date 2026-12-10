# The subquotient theorem for linear real reductive groups

`SubquotientTheoremStatement` concerns a linear real reductive group of inner
type and an irreducible admissible Hilbert representation `π`. It gives a
minimal parabolic pair `P`, a finite-dimensional irreducible Hilbert
representation `σ` of `M`, and a complex exponent `ν` on the split part of `P`.
Minimality means that `𝔞` is maximal abelian in the symmetric Lie directions,
as in `Langlands.Archimedean.IsMinimalParabolicPair`. A submodule of the
Harish-Chandra module of `P.normalizedInduction σ ν` maps surjectively to
that of `π`, intertwining both the maximal compact action and the complexified
Lie algebra action. The Harish-Chandra spaces are the smooth `K`-finite
vectors with the actions specified by `IsHarishChandraModuleOf`.

Wallach, *Real Reductive Groups I*, §§4.1.4–4.1.5, printed pp. 110–111, and
§§4.2.1–4.2.3, printed pp. 112–113 (1988), uses the finite parabolic
quotients to embed a finitely generated admissible Harish-Chandra module
into induction from a finite-dimensional module of the full minimal
parabolic. The nilradical acts unipotently on the finite parabolic quotients,
and hence trivially on their irreducible composition factors. The split
component acts on each factor by a scalar character and its exponent can
absorb the normalization shift `ρ`. Compact-picture exactness induces the
composition filtration, so an irreducible constituent occurs in a principal
series for one of the factors. Knapp, *Representation Theory of Semisimple
Groups*, §VIII.9, printed p. 238 (1986), gives the subrepresentation theorem
for connected groups.
