# The tangent quotient of the Harris unitary pair

The module `HarrisUnitaryArchimedeanPair` defines the pair \((\mathfrak g,K_{0,\infty})\) of the real unitary group \(U(n-1,1)\times\prod_{i\ne d}U(n)\) of a Harris datum: \(\mathfrak g=\prod_{i\in I}\mathfrak{gl}_n(\mathbb C)\) (`HarrisUnitaryLieAlgebra n I`), the group \(K_{0,\infty}\) of unitary elements whose component at the distinguished index \(d\) commutes with the signature matrix \(J=\mathrm{diag}(1,\dots,1,-1)\) (`harrisUnitaryK n I d`, with \(J\) = `signatureMatrix n (n - 1)`), and its complexified Lie algebra \(\mathfrak k\) (`harrisUnitaryKAlgebra n I d`) of the \(X\) with \(X_dJ=JX_d\). The algebra \(\mathfrak k\) contains every factor \(i\ne d\), so the tangent quotient \(\mathfrak g/\mathfrak k\) only sees the distinguished factor.

This module identifies \(\mathfrak g/\mathfrak k\) with the matrices \(Y\) satisfying \(YJ+JY=0\), and shows that the compact factors away from \(d\) act trivially on it. Consequently every value of a relative cochain is invariant under these factors, and the relative cohomology vanishes when the coefficient module has no nonzero vector invariant under them.

## Declarations

In the namespace `Langlands.Shimura`.

- `harrisUnitaryOffDiagonal n`: the complex subspace of \(M_n(\mathbb C)\) of the \(Y\) with \(YJ+JY=0\), defined as the kernel of \(Y\mapsto YJ+JY\). Since \(J\) is diagonal with entries \(\pm1\), these are the matrices whose blocks for the \((n-1,1)\) splitting are off-diagonal.
- `harrisUnitaryTangentProjection n I d`: the \(\mathbb C\)-linear map \(\mathfrak g\to\) `harrisUnitaryOffDiagonal n`, \(X\mapsto X_dJ-JX_d\); `harrisUnitaryTangentProjection_val` gives its value.
- `harrisUnitaryRelativeTangentEquiv n I d`: the linear isomorphism \(\mathfrak g/\mathfrak k\cong\) `harrisUnitaryOffDiagonal n` induced by this map; `harrisUnitaryRelativeTangentEquiv_mk` gives its value on the class of \(X\).
- `harrisUnitaryRelativeTangent_mk_ad_eq`: for \(k\in K_{0,\infty}\) whose component at \(d\) is the identity matrix, \(\mathrm{Ad}(k)X\) and \(X\) have the same class in \(\mathfrak g/\mathfrak k\).
- `harrisUnitaryCochain_apply_fixed_of_distinguished_one`: for a representation \(\rho\) of \(K_{0,\infty}\) and a representation \(\pi\) of \(\mathfrak g\) on \(V\), and a cochain \(f\) in `(harrisUnitaryPair n I d).cochains ρ π q`, \(\rho(k)f(x)=f(x)\) for every such \(k\) and every \(x\in\mathfrak g^q\).
- `subsingleton_harrisUnitaryCohomology_of_no_compact_invariants`: if \(0\) is the only vector of \(V\) fixed by all \(k\in K_{0,\infty}\) whose component at \(d\) is the identity, then `(harrisUnitaryPair n I d).cohomology ρ π q` has at most one element, for every \(q\).

No hypothesis on \((\rho,\pi)\) is needed: the last two statements use only that cochains are \(K_{0,\infty}\)-equivariant and vanish when one argument lies in \(\mathfrak k\).

## Proof

- Projection. \(J^2=1\) (`signatureMatrix_sq`), so \((X_dJ-JX_d)J+J(X_dJ-JX_d)=X_dJ^2-J^2X_d=0\), and the commutator lands in the off-diagonal space. Its kernel is \(\mathfrak k\), by `mem_harrisUnitaryKAlgebra`. It is surjective: for \(Y\) with \(YJ+JY=0\), one has \(J(YJ)=-Y\), and the element of \(\mathfrak g\) equal to \(\tfrac12 YJ\) at \(d\) and \(0\) elsewhere maps to \(\tfrac12(Y+Y)=Y\). The isomorphism is the first isomorphism theorem (`LinearMap.quotKerEquivOfSurjective`), after rewriting \(\mathfrak k\) as the kernel.
- Trivial action. If \(k_d=1\), then \((k^{-1})_d=1\) as well, so \((\mathrm{Ad}(k)X)_d=k_dX_dk_d^{-1}=X_d\), and both elements have the same image under the projection.
- Invariance of cochain values. A cochain \(f\) vanishes when one argument lies in \(\mathfrak k\) (`mem_relativeCochains_iff`). By multilinearity, replacing the arguments \(x_i\) one at a time by \(y_i\) with \(y_i-x_i\in\mathfrak k\) does not change the value: induction over the finite set of replaced indices with `AlternatingMap.map_update_add`. Applied to \(y_i=\mathrm{Ad}(k)x_i\), the previous step gives \(f(\mathrm{Ad}(k)x)=f(x)\), and \(K_{0,\infty}\)-equivariance gives \(f(\mathrm{Ad}(k)x)=\rho(k)f(x)\).
- Vanishing. Every value of a cocycle is then fixed by these \(k\), so it is zero under the hypothesis. Hence the cocycle module is a subsingleton, and so is its quotient, the cohomology.

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`.

- Prop. 2.3(i), printed p. 105: the unitary group of the Harris datum is of type \(U(n-1,1)\) at one infinite place of \(F\) and of type \(U(n)\) at the others.
- §3.2, printed p. 110: \(H^\bullet(\mathfrak g,K;\rho)\) is the cohomology of the complex \(\mathrm{Hom}_K(\wedge^\bullet\mathfrak p,\rho)\) with \(\mathfrak p=\mathfrak g/\mathfrak k\).
- §3.3, Lemma 3.9, printed p. 118: for a real unitary group \(U(\mathbb R)\) with maximal compact subgroup \(K\) and a discrete series representation \(\rho\) in the relevant L-packet, \(H^i(\mathfrak u,K;\rho\otimes\xi)\) is \(\mathbb C\) for \(i=\tfrac12\dim G/K\) and \(0\) otherwise.

For the compact factors of type \(U(n)\) the tangent quotient is zero, and the relative cohomology of such a factor is the space of invariants in degree \(0\). This module proves the corresponding statement for the full product pair of the Library: the factors \(i\ne d\) contribute no tangent directions, and the cohomology vanishes when the coefficients have no nonzero invariants under these factors. The identification of \(\mathfrak g/\mathfrak k\) with off-diagonal matrices is the Cartan decomposition of \(\mathfrak{gl}_n(\mathbb C)\) for the involution \(\mathrm{Ad}(J)\). Neither statement is written out in the source; both are proved here directly.
