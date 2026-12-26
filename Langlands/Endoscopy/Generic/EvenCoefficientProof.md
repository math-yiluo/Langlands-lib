# Proof of the even orthogonal coefficient formula

The theorem `Langlands.Endoscopy.Generic.evenCoefficient` proves
`EvenCoefficientStatement` of `Langlands.Endoscopy.Generic.EvenCoefficient`.
Let \(F\) be a finite extension of \(\mathbb Q_p\), \(G\) the rational even
special orthogonal group `evenPoints m d` with Lie algebra
\(Y\) = `lieSpace m d` and pinned unipotent subgroup \(U\) = `evenUnipotent m d`,
\(\mu\) a Haar measure on \(G\), \(dY\) an additive Haar measure and \(e\) a
chart at \(0\) given by the matrix exponential. The statement provides one
rescaling \(r\mu\), \(r > 0\), that is right invariant and agrees with \(dY\)
on small conjugated chart images. For every unitary additive character
\(\psi\) and every scale \(c\) it also provides the point
\(x = \tfrac12\,\)`shift m F` and an open compact lattice \(L\). For every
injective coordinate map \(C\) onto the centralizer of \(x\) and every weight
\(w\), the volume ratio \(q\) is nonzero, and some orbit term \(A\) at \(x\)
with weight \(w\) and frame mass \(q\) has an integral satisfying
`WhittakerExpansion` for the trace pairing \(c \cdot\) `lieTrace m d` and
the Whittaker character `evenWhittaker m d ψ c`. That expansion gives the
Whittaker lattice tests at \(x\). It also gives a character expansion in which
the integral of \(A\) is the regular distribution of the distinguished orbit,
whose coefficient is the genericity indicator under multiplicity one.

The proof assembles five results, all for the same group:

- `classicalPatch` (module `Langlands.Endoscopy.Generic.ClassicalPatchProof`),
  for the common normalization of the Haar measure and the orbit patches;
- `evenAction` (module `Langlands.Endoscopy.Generic.EvenActionProof`), for the
  right invariance of every Haar measure;
- `evenFiltration` (module `Langlands.Endoscopy.Generic.EvenFiltrationProof`),
  for the regular point, the lattice and the Whittaker lattice criterion;
- `classicalGerms` (module `Langlands.Endoscopy.Generic.ClassicalGermsProof`),
  for orbital distributions and the prepared character expansion;
- `evenHowe` (module `Langlands.Endoscopy.Tempered.EvenHoweProof`), for the
  local Howe bounds that the expansion requires.

## Normalizing the measure

The even orthogonal component of `classicalPatch`, applied to \(\mu\),
\(dY\) and \(e\), gives \(r > 0\) such that \(r\mu\) is a Haar measure
matching \(dY\) on small conjugated chart images. It also gives the patch
assertion at every nilpotent \(x\) with \(x^{2m} \ne 0\). The last component
of `evenAction` gives right invariance of \(r\mu\). Neither step depends on
\(\psi\) or \(c\), so these choices come before the quantifiers over
\(\psi\) and \(c\), as the statement requires.

## The regular point and its lattice

Fix \(\psi\) and \(c\) and put \(\beta = c \cdot\) `lieTrace m d`.
`evenFiltration` (at universe `0`) gives the point \(x\) with
\(x = \tfrac12\,\)`shift m F` and the symmetry and nondegeneracy of
\(\beta\). It shows that \(x\) is nilpotent with \(x^{2m} \ne 0\) and
satisfies the negative simple root condition `EvenNegative`. It also gives
the derivation \(D\) with \(Dz = xz - zx\), an open compact lattice \(L\)
whose scaled subgroups match the annihilators under \(D\), and an element
\(s\) with \(s^k \to 0\). Its final assertion is a criterion: an orbit patch
of the stated form along the annihilator of \(L\) and the sequence \(s^k\)
yields `WhittakerLattices`.

The even orthogonal component of `classicalGerms`, at the scale \(c\) and
the measure \(r\mu\), gives the invariance of \(\beta\) under \(G\), a
quotient orbital distribution \(R\) at every nilpotent (taken at \(x\)), and
the prepared expansion at every point with the three regularity properties
above. The patch assertion of `classicalPatch` at \(x\) supplies a linear map
with the same commutator formula as \(D\), so the two maps are equal.

## The orbit term and the lattice tests

Fix a coordinate map \(C\), its measure and a weight \(w\). The patch
assertion, applied to \(L\), \(R\) and \(C\), shows \(q \ne 0\). It also
gives an orbit term \(A\) with \(A.x = x\), weight \(w\) and frame mass \(q\),
whose integral is again a quotient orbital distribution at \(x\), together
with an orbit patch formula for every open compact subgroup \(B\) and every
sequence tending to \(0\) that are compatible with \(D\). Take for \(B\) the
annihilator of \(L\) for the self-dual bicharacter
`isSelfDualBicharacter_pairingCharacter ψ hs hn`, which is open and compact
because \(L\) is. The matching of \(L\) and the convergence of \(s^k\) come
from `evenFiltration`. The criterion of `evenFiltration` then gives
`WhittakerLattices` for the integral of \(A\) at \(x\).

## The character expansion

Apply the prepared expansion of `classicalGerms` at \(x\), with the
integral of \(A\) as distinguished distribution. It gives orbit
representatives with \(a_0 \mapsto x\), the fiber function whose zero fiber
is the nilpotent cone, and a germ whose dimension is \(2m(m+1)\) and whose
regular distribution at \(a_0\) is the integral of \(A\). To obtain the
expansion with coefficients, the expansion needs local Howe bounds for each
member of the character family along the sequence \(s^k\). `evenHowe`
supplies these from the invariance of \(\beta\) and the right invariance of
\(r\mu\), for every irreducible admissible member.

The resulting germ with coefficients is the one in `WhittakerExpansion`.
Assume multiplicity one for every member. The lattice hypothesis at
\(a_0\) is `WhittakerLattices` for \(x\), the integral of \(A\) and the
dimension \(2m(m+1)\), after rewriting the point, the regular distribution
and the dimension of the germ at \(a_0\). The previous section proved
exactly this. So the expansion holds at the distinguished orbit, and its
coefficient for each member is the indicator that the member has a nonzero
\(\chi\)-Whittaker functional.
