# The cameral defect under a change of ground scheme

Ngô defines \(\delta(a)\) on geometric Hitchin parameters in §4.9
and uses the same integer on pointed strata in §§5.6.1–2 and 5.6.5–6
(*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), Corollaire 4.9.4, p. 70, and pp. 100–101).
`CameralDeltaBaseChangeStatement` states a compatibility derived from
the split cameral description. It compares two ways of computing that
integer when the pointed family is constructed over an extension of the
ground field.

Let \(B\to B_0\) be a morphism of schemes, \(X_0\) smooth and
quasi-compact over \(B_0\), and \(X\) smooth over \(B\) with a cartesian
square over \(X_0\). Take a finite \(T_0\to C_0\) over \(X_0\) invariant
under the given group scheme action, an open in \(C_0\), and a
characteristic parameter \(a_0\) indexed by \(A_0/B_0\).
Use a finite \(P_0\to X_0\) with `DeckSections` for finite groups \(W,D\)
and a finite free integral lattice with an action of \(W\rtimes D\).

For any \(A/B\) mapping to \(A_0\) over \(B_0\), `changedParameter`
reindexes the family and changes its ground scheme. Pull back the open,
cover, action, and deck sections along the corresponding projections.
Let \(r:U\to U_0\) make the square of regular inclusions over
\(A\to A_0\) cartesian, as in `ParameterBaseChangeStatement`.
The changed action still preserves the cover map. Write \(Y\) and
\(Y_0\) for the split cameral families over \(U\) and \(U_0\).
The conclusions are

* an equivariant map \(Y\to Y_0\) identifying \(Y\) with the pullback
  along \(r\),
* equality of `cameralDelta` at every geometric point \(t\) of \(U\)
  and at its composite with \(r\), using the same algebraically closed
  field and lattice, and
* equality of `deltaAtPoint` at every \(x\in U\) and \(r(x)\in U_0\).

The last comparison involves geometric residue fields which can differ.
It identifies the level sets and upper sets on \(U\) with inverse images
of the corresponding sets on \(U_0\). Composing with a pointed chart
and restricting to its anisotropic open preserves this equality. For the
universal parameter one takes \(A=A_0\times_{B_0}B\) and uses
`evaluation_changeRepresentation`. No preservation of reduced
subscheme structures under arbitrary base change is asserted.
