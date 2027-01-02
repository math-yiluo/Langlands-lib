# Generic globalization for quasi-split unitary groups

`Langlands.Global.UnitaryMatrixModel.UnitaryGenericGlobalizationStatement`
is the generic version of `UnitaryDiscreteGlobalizationStatement`. It
states an existence result and gives no proof. Its source is C. P. Mok,
*Endoscopic classification of representations of quasi-split unitary groups*,
arXiv:1206.0882v5, Lemma 3.3.2, pp. 55–56. The choice of fields, level and
spherical support follows §7.2, Lemmas 7.2.1 and 7.2.3, pp. 192–193,
the proof on pp. 193–195, Corollary 7.2.4 and Remark 7.2.5, pp. 195–196.
Use the standard embedding with trivial character.

## Statement

Let \(E/F\) be a quadratic extension of p-adic fields in a tower over
\(\mathbf Q_p\). Put \(d=\texttt{SplitBC.size b n}\), either \(2n\) or
\(2n+1\), and let \(\pi\) be an irreducible complex representation of
`QuasiSplitUnitary.points F E b n` on \(V\), square integrable modulo
the centre for a Borel Haar measure on the quotient.

There exist a totally real number field \(K\) and a totally imaginary
quadratic extension \(L/K\), a basis \(\beta\) and nonidentity automorphism
\(\sigma\), a finite place \(u\) with unique place \(z\) above it, and
bicontinuous identifications \(F\simeq K_u\) and \(E\simeq L_z\). They
respect the field tower, basis and conjugation as in `IsFieldAt`.
For \(G=\texttt{signedGroup β σ b n}\) there are finite levels `Kf v` in
\(G(K_v)\), standard hyperspecial for \(v\ne u\) and equal to the
integral subgroups in the chosen basis almost everywhere.

For every choice of split central torus data and right invariance as
in the automorphic quotient space, there exist a closed irreducible
summand \(P\) of the right regular representation on that space and a
nonzero linear map \(T_u:V\to P\). This map is equivariant through
`finitePointsHomeomorph` at \(u\), with image fixed by `Kf v` for all
finite \(v\ne u\). These are the conditions of `IsDiscreteGlobalization`.
For **this same** \(P\), for each family `D` realizing the general linear
cuspidal spectra over \(L\), there exist the following data.

* Distinct cuspidal summands \(P_j\) of positive degrees \(N_j\) summing
  to \(d\), satisfying `IsGenericGlobalParameter`. At each finite
  \(v\ne u\) their spherical Satake multisets together give the standard
  lift of \(P\) in every presentation over \(v\). The two split places
  give mutually inverse lists, while an inert place gives inverse pairs
  and an extra \(1\) for odd \(d\).
* For each \(j\), an irreducible admissible representation \(\tau_j\) of
  \(\mathrm{GL}_{N_j}(E)\) on \(W_j\) and a nonzero linear map
  \(T_j:W_j\to P_j\). For every \(g\) and \(y\),
  \[
    T_j(\tau_j(g)y)=R_j(\operatorname{placeInclusion}_z(e_z(g)))T_j(y).
  \]
  Here \(e_z:E\simeq L_z\) acts entrywise and \(R_j\) is the cuspidal
  right action of `D (N j)`.

The fields have the common universe `u` and \(W_j\) has the universe `w`
of \(V\). An admissible smooth representation at a p-adic place is the
union of the finite-dimensional fixed spaces along a countable base of
compact open subgroups. One may transport it to a space in `w`.

## Relation to the globalization argument

The field, level, signed realization and construction of \(T_u\) are
explained in `UnitaryDiscreteGlobalizationStatement`. In the proof of
Lemma 7.2.3 the archimedean infinitesimal characters force genericity.
At \(u\) nonvanishing against a cuspidal test gives an elliptic twisted
standard parameter (p. 195). A repeated global block would repeat local
constituents there, contradicting ellipticity. A pair of distinct
conjugate-dual blocks would likewise contribute either a dual pair or
repeated constituents. Thus the generic support consists of distinct
conjugate self-dual unitary cuspidal representations. They descend modulo
the positive split centre, as explained in `UnitaryGenericParameter`.
Changing the quotient Haar normalization or the presentation of the split
centre changes only their realization.

Corollary 7.2.4 gives spherical standard parameters away from \(u\) and
infinity. Applying unramified transfer to the spherical Hecke functions
at such a place gives the equality of Satake classes for the classified
summand in Lemma 3.3.2(2). On the general linear side direct sum gives
multiset union. `MatchesAt` writes this equality as eigenvalue tests on
fixed vectors, using the split and inert calculations of
`UnitaryGenericParameter`. A change of compatible local coordinates
transports these tests, including the normalized valuations. Interchanging
the split projections interchanges the two multisets.

Finally take the smooth factor of each cuspidal representation at
\(z\) and tensor with fixed nonzero vectors at the remaining places,
using the reference vectors almost everywhere. This yields the maps
\(T_j\). No local packet assertion at \(u\) occurs in the statement.
For the empty residual group \(d=0\), take the trivial summand and the
empty cuspidal sum. The spherical tests then have trivial action and
empty multisets.
