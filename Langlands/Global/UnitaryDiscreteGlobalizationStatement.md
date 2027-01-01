# Discrete globalization for the signed unitary group

`Langlands.Global.UnitaryMatrixModel.UnitaryDiscreteGlobalizationStatement`
states the representation and level assertions of Mok, *Endoscopic
classification of representations of quasi-split unitary groups*,
arXiv:1206.0882v5, §3.3, Lemma 3.3.2(1),(3), pp. 55–56. It uses
the choices of Lemmas 7.2.1 and 7.2.3, pp. 192–193. The statement omits
the embedding character, the generic parameter in (2) and the auxiliary
conditions at infinity in §7.2. The module does not prove globalization.

## Local and global data

Let \(E/F\) be a quadratic extension of p-adic fields in a tower over
\(\mathbf Q_p\). With parity `b` and \(n\) hyperbolic pairs put
\(d=\texttt{SplitBC.size b n}\). Take an irreducible complex
representation \(\pi\) on \(V\) of `QuasiSplitUnitary.points F E b n`.
Assume `IsSquareIntegrableModCenter π ν` for a Borel Haar measure
on the quotient by the centre. This includes admissibility, a unitary
central character and square integrability on the quotient of the
coefficient norms for the smooth dual.

The conclusion supplies a totally real number field \(K\), a totally
imaginary quadratic extension \(L/K\) with basis \(\beta\) indexed by
`Fin 2` and nonidentity \(K\)-automorphism \(\sigma\), and a finite
place \(u\) with unique place \(z\) above it. The identifications
\(F\simeq K_u\) and \(E\simeq L_z\) are bicontinuous. `IsFieldAt`
identifies the two inclusions of \(K\), carries \(\beta\) to the
local basis \(B\) and carries \(\sigma\) to the local conjugation.
In particular `finitePointsHomeomorph` identifies the local group
with the points of \(G=\texttt{signedGroup β σ b n}\) over \(K_u\).
Here `signedGroup` abbreviates the signed unitary scheme in dimension
\(d\), with affineness inherited from `HermitianIsometry`.

For every finite \(v\) a subgroup `Kf v` of \(G(K_v)\) is specified.
At every \(v\ne u\) it satisfies `IsStandardHyperspecial`, including
unramifiedness of \(L/K\) there and the standard lattice test over
the quadratic algebra. At all but finitely many places it equals
`integralSubgroup β σ d v` in the global coordinates. The latter
condition makes the level compatible with the adelic matrix model.
There is no fixed-vector condition at \(u\).

## Discrete occurrence

For each central map \(i:T\to G\) from a split torus with injective
restriction on characters of finite-index image, take the positive
real torus quotient and its measure `positiveRationalQuotientHaarMeasure`.
As in `quotientL2RightAction`, assume right invariance of Haar measure
on `normOneSubgroup`. Let \(R\) denote the right translation action
on the corresponding `QuotientL2`. The conclusion for these choices
is the existence of \(P,T_u\) satisfying `IsDiscreteGlobalization`.

* \(P\) is a nonzero closed invariant subspace with no proper nonzero
  closed invariant subspace.
* \(T_u:V\to P\) is a nonzero linear map. For every \(g\) of the
  given local group and \(y\in V\),
  \[
  T_u(\pi(g)y)=R(\operatorname{ofPlace}_u(\operatorname{loc}_u(g)))T_u(y),
  \]
  where \(\operatorname{loc}_u\) is `finitePointsHomeomorph`.
* \(R(\operatorname{ofPlace}_v(k))T_u(y)=T_u(y)\) for all \(y\),
  every finite \(v\ne u\) and every \(k\in\texttt{Kf v}\).

The centre in positive dimension is the norm-one torus, anisotropic
over \(K\). Thus \(G\) has trivial group of rational characters
(over \(L\) conjugation acts on the determinant by inversion), and
the split torus in the quotient has rank zero. The quotient is the
ordinary automorphic quotient of Mok. Reductivity gives unimodularity.

## Derivation and conventions

Use the extension of Lemma 7.2.1 and the standard compact test function
away from \(u\) and infinity in the proof of Lemma 7.2.3. One can
use the trivial embedding character for this assertion about
representations. The signed convention gives the same quasi-split
group as the unsigned antidiagonal on p. 5. Indeed, for \(d>0\)
choose \(a=(-1)^n\) in odd dimension and any nonzero trace-zero
element in even dimension. In the convention with conjugation on
the first variable, use diagonal entries \(1\) on the first \(n\)
axes, \(a(-1)^i\) on the axes opposite them for \(0\le i<n\), and
\(1\) on the middle axis if present. This changes the unsigned
matrix to \(a\) times the signed matrix, since
\(\sigma(a)=(-1)^{d-1}a\). Conjugating the isometry equation gives
the equivalent convention with conjugation on the second variable.
Use the prescribed representation in these coordinates at \(u\).

The standard compact test can be taken in the signed coordinates
at all other finite places. The same diagonal change works there
with a local unit for \(a\), since in the unramified quadratic case
one may subtract the conjugate of a lift of a residue field element
outside the base residue field. This also works at dyadic places.
In the split case take \((1,-1)\) for a trace-zero unit. The global
basis gives a basis of the integral closure locally outside a finite
set, as explained in `UnitaryStandardCompact`. No condition on
ramification at \(u\) is imposed.

Realize the discrete automorphic representation of Lemma 7.2.3 as a
closed irreducible subspace of the right regular representation.
In its restricted tensor product fix a nonzero vector at infinity
and nonzero standard fixed vectors at the other finite places,
using the reference vectors almost everywhere. Tensoring with
these vectors gives \(T_u\) by the identification of the smooth
factor at \(u\) with \(\pi\). This construction gives the displayed
equivariance and all the fixed-vector conditions simultaneously.
Irreducibility of \(\pi\) makes \(T_u\) injective.

For \(d=0\) use the fields from Lemma 7.2.1, the trivial groups and
the one-dimensional representation on constant functions. This
extends the positive-dimensional formulation to the empty residual
block.
