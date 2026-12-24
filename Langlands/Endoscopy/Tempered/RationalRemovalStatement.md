# A single fixed generic image in normalized induction

`Langlands.Endoscopy.Tempered.RationalRemovalStatement` is a conditional
connected-group reduction of the scalar comparison in AGIKMS, Appendix
D.2, pp. 181–182, and D.4, pp. 188–189. It separates the consequences of
the action on the generic constituent from the comparison of regular
nilpotent coefficients.

## The inducing data

Let \(G\) be connected reductive over a nonarchimedean local field \(F\)
of characteristic zero. Fix a maximal split torus, a generic cocharacter
\(\nu\) determining the positive system and a cocharacter \(\zeta\)
nonnegative on the simple roots. The parabolic \(D\) is the rational-point
datum of \(\zeta\). On the radical \(U\) of \(\nu\) take
\[
  \chi(u)=\psi\left(\sum_{\alpha} C_\alpha(u)\right)
\]
with a unitary additive character and continuous `SimpleCoordinates`.
Assume a rational normalizer representative aligning the simple roots
of the associated opposite Levi with those of this Levi (`Aligned`) and
preserving the corresponding coordinate values (`Compatible`). The Levi
character is the restriction of this very character to \(U\cap D.M\).

Take a finite `CharacterFamily` of admissible irreducible Levi
representations \(\rho_b\), all unitarizable. Assume `SmoothStrong` for
the Levi pairing, so precisely one index is generic and its pairing is
identically one. At each generic index assume Whittaker dimension one.
For a lift \(W:D\to D\), retain the indices for which pullback by the
inverse Levi automorphism preserves the isomorphism class. Write \(R_b\)
for their normalized smooth inductions and \(A_b\) for equivariant
endomorphisms. `FixesOneCopy` means that for some retained index there
is a nonzero equivariant map from a generic irreducible representation
to \(R_b\) whose image \(A_b\) fixes pointwise.

## Consequences

For a Borel Haar measure \(dg\), `RemovalResult` gives admissibility and
finite admissible irreducible splittings of all \(R_b\). The sum \(I\)
of the distributions `twistedDistribution` for \(R_b,A_b,dg\) takes
value one at some nonzero Schwartz–Bruhat test on \(G(F)\). For every
such family of splittings the operators fix all generic summands.
These conclusions require no transfer data.

For each splitting, let \(\sigma\) be a finite admissible irreducible
family on a locally compact Hausdorff totally disconnected group \(H\)
with Borel Haar measure \(dh\). Specify a relation on the two
Schwartz–Bruhat spaces and `RegularTest` for that relation, the source
occurrences, the target family, the measures and the subgroup characters.
For every target datum assume `SmoothStrong` and require the given
weights to equal the corresponding pairing at the identity. Let \(S\)
be `σ.weighted` for \(dh\) and these weights. Then
\[
  (\forall f,f'\text{ matching},\ S(f')=e I(f))
  \quad\Longrightarrow\quad e=1
  \quad\text{and}\quad S(f')=I(f)\text{ on every matching pair}.
\]
The hypothesis allows any complex \(e\).

`RegularTest` includes the character expansions, Whittaker coefficients,
linear independence, transfer and Weil normalization data. Its auxiliary
field and additive character are internal to that structure. Identifying
them with \(F,\psi\) for a particular transfer construction, realizing
the regular tests, obtaining compatible coordinates and proving Levi
multiplicity one are outside this reduction. It does not state the full
Theorem D.2.1 or treat the disconnected group of Remark D.2.2.
