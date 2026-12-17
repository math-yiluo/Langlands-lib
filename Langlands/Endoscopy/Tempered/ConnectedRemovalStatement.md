# Removing the scalar on a connected group given local comparison data

`Langlands.Endoscopy.Tempered.ConnectedRemovalStatement` isolates the
implication in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Appendix D, §D.2, pp. 181–182 and §D.4,
pp. 188–189. It is an intermediate statement. In particular, the geometry
of the unipotent orbits, finite splitting of tempered induction, and the
local expansion and transfer data are hypotheses.

## The distributions

Let \(G\) be a locally profinite group with Haar measure \(\mu\).
The parabolic data are a closed subgroup \(P\) with \(G=PC\) for compact
\(C\), a homomorphism \(q:P\to M\), and a smooth character \(\delta\)
of \(P\) supplying the normalization. Let \(\rho_b\), \(b\in J\), be
a finite family of irreducible admissible complex representations of
\(M\). For an automorphism \(W\) of \(M\) put
\[
 J^W=\{b:\rho_b\circ W^{-1}\simeq \rho_b\},\qquad
 I_b=\operatorname{Ind}_{P}^{G}(\delta\otimes(\rho_b\circ q)).
\]
`FixedClass` and `fixedInduction` use this indexing and the smooth
function model of induction. For each \(b\in J^W\) assume admissibility,
a finite splitting into irreducible admissible summands, and a
self-intertwiner \(T_b\) of \(I_b\). In §D.2 the self-intertwiner is
the product of the extension pairing with the normalized operator.
The distribution on \(G\) is
\[
 A(f)=\sum_{b\in J^W}\operatorname{tr}\bigl(T_b I_b(f\,d\mu)\bigr).
\]
`occurrenceFamily` takes **all** summands in these splittings, retaining
repeated copies.

Let \(H\) be the second locally profinite group, with Haar measure
\(\nu\) and a finite family of irreducible admissible representations
\(\sigma_a\). Its distribution is
\[
 B(f')=\sum_a t_a\operatorname{tr}\bigl(\sigma_a(f'\,d\nu)\bigr).
\]
`Proportional matchTest A B e` means \(B(f')=eA(f)\) for every pair
of matching Schwartz–Bruhat functions on \(G,H\). The intended relation
is transfer for the factor normalized by the given Whittaker datum.
The same measures, match relation and families occur in `RegularTest`.
There is no hypothesis that \(e\) is nonzero.

## Local inputs and conclusion

* Fix subgroup characters \((U,\chi)\) and \((U_M,\chi_M)\).
  Assume \(U\) closed and a limit of compact subgroups, \(\ker\chi\)
  open, `HeredityGeometry` for these characters and the above parabolic
  data, and smoothness of every \(\rho_b\circ q\).
* For the Levi, `SmoothStrong` gives one generic member with trivial
  pairing, unique in the whole family. Assume that a generic member
  has Whittaker dimension one and belongs to \(J^W\). `FixesGeneric`
  requires the operator to act by the identity on each generic summand
  in the splittings.
* For \(H\), specify a finite family of Whittaker data indexed by the
  regular orbits in its expansion. Assume `SmoothStrong` at each one.
  The packet pairings may vary with the datum, with common identity
  values \(t_a\).
* `RegularTest` supplies the two scaled local expansions, transfer of
  tests and regular orbital terms, independence on the source, the
  Whittaker interpretations of coefficients, and the normalization data
  for the Fourier and nilpotent transfer factors of §§D.3–D.5. It uses
  the specified characters, including \((U,\chi)\) on \(G\).

Under these inputs, proportionality implies \(e=1\), equality on every
matching pair, and existence of a nonzero Schwartz–Bruhat \(f\) with
\(A(f)=1\). The detecting test is on \(G\) alone. This formulation
does not assert a transfer mate for that particular test. The component
indices in Remark D.2.2 are absent in the connected calculation.
