# The splitting comparison for split symplectic and odd special orthogonal groups

`Langlands.Endoscopy.SplitBC.splittingStatement` proves
[`SplittingStatement`](SplitBCStatement.md). Its ten conjuncts use the same
[matrix models](SplitBC.md) for $\mathrm{Sp}_{2n}$ and $\mathrm{SO}_{2n+1}$.
The proof introduces the conjunction in the order below. Each entry is a
proved theorem, so the combined result requires no additional hypotheses.

## The triangular subgroup and simple roots

Over a characteristic-zero field $F$, [flagStatement](SplitBCFlagProof.md)
identifies the upper triangular subgroup with the stabilizer of the initial
isotropic flag through dimension $n$ and with the product $TU$ of the
diagonal torus and the upper unitriangular subgroup.
[torusStatement](SplitBCTorusProof.md) shows that the parameters
$t\in(F^\times)^n$ give exactly the diagonal group elements $D(t)$, each
once.

[root](SplitBCRootProof.md) gives the laws of the injective additive root
maps $x_i$ into $U$, preservation of the form and determinant one.
[conjugation](SplitBCConjugationProof.md) connects these maps to the same
torus by $D(t)x_i(a)D(t)^{-1}=x_i(\alpha_i(t)a)$.

## The character in these coordinates

Using one-based indices, [coordinateStatement](SplitBCCoordinateProof.md)
gives additive coordinates $c_i(u)=u_{i,i+1}$ with
$c_i(x_j(a))=\delta_{ij}a$. Thus the sum of the selected entries of
$x_j(a)$ is $a$. For any nontrivial additive character $\psi$,
[whittakerStatement](SplitBCWhittakerProof.md) gives

$$
\chi(u)=\psi\Big(\sum_{i=1}^n c_i(u)\Big),\qquad
\chi\circ x_j=\psi\ne 1.
$$

The `RootLaws` argument needed to form `rootHom` in the restriction is
available from `root`. At rank zero the sum is empty and there are no
restrictions to test. In rank one [rankOne](SplitBCRankOneProof.md) gives
the two Gram matrices, weights $t^2$ and $t$ respectively, and the root
matrices. In $\mathrm{SO}_3$ the entry $-a^2/2$ lies in position $(1,3)$,
so it leaves the character coordinate $(1,2)$ unchanged.

## Forms and dual parameters

[blockForm](SplitBCBlockFormProof.md) reorders hyperbolic pairs. It gives
the form $-\texttt{Matrix.J}$ and the symplectic membership criterion for
Sp, and the even hyperbolic polar matrix on deleting the middle coordinate
for odd SO. Over $\mathbb C$, [signedForm](SplitBCSignedFormProof.md)
gives an invertible diagonal change of basis from the Gram matrix to the
signed antidiagonal. This congruence compares the forms only.

Finally [dualStatement](SplitBCDualProof.md) proves the parameter tests
for the standard inclusions. For any group $\Gamma$ and complex matrix
representation $\rho$ of the indicated dimension it gives both directions
of the corresponding criterion. `ForOddSO n` in dimension $2n$ and `ForSp n`
in dimension $2n+1$ are equivalent, respectively, to conjugating the entire
image into $\mathrm{Sp}_{2n}(\mathbb C)$ and $\mathrm{SO}_{2n+1}(\mathbb C)$.
In each case a single change of basis works for every $\gamma\in\Gamma$.
