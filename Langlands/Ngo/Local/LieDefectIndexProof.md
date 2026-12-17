# The index of invariant Lie tensors

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §3.7.5 (p. 47) and Corollary 3.8.3 (p. 49),
relates the local dimension formula to a space of invariant tensors.
`lieDefectIndex` proves `LieDefectIndexStatement` for that vector space
using cameral normalization and the specialization of invariant one-forms.
The comparison with the geometric kernel is separate.

Write $R=K[[t]]$, let $A$ be the cameral algebra of the arc $a$, and let
$C$ be its normalization. Put $U=K\otimes_{\mathbb Z} X$ and $V=U^\vee$,
with the contragredient Weyl action on $V$. The map of interest is

$$
F\colon (A\otimes_K V)^W\longrightarrow(C\otimes_K V)^W.
$$

Fix a geometric generic lift $x$ with free orbit and its monodromy map
$\pi$. Write $\Omega$ for the separable closure of $K((t))$ used for
evaluation. Choose a normalized branch above $x$. Composing its projection
with the inclusion of the branch integers into $\Omega$ gives a map
$q\colon C\to\Omega$. Its restriction along $A\to C$ is the evaluation
map $p$ at $x$. In `branch_comp` this follows from agreement on the two
factors of the tensor product defining $A$.

For each fixed module we evaluate an $R$-basis and write the resulting
vectors as rows in a common $K$-basis of $V$, extended to $\Omega$.
`LieIndex.HasDisc` records the existence of such an $R$-basis with the
square of its row determinant equal to the image of an element of $R$
up to a unit of $R$.

## The cameral algebra

Good characteristic makes $|W|$ invertible in $K$. Applying
`latticeSelfDuality` to the character lattice gives an equivariant
isomorphism $B\colon U\to V$. Its inverse induces a perfect invariant
pairing on $V$ by $(v,w)\mapsto v(B^{-1}w)$.

By `toralInvariantFormsBaseChange`, specializing the differentials of
polynomial generators of the toral invariants gives an $R$-basis of
$(A\otimes_K U)^W$. Its evaluated
determinant in coordinates from a lattice basis is the Jacobian at $x$.
By `toralJacobian`, its square is a nonzero constant times the value of
the root discriminant. The lift condition identifies this value with
the image of $D=a(\operatorname{disc}_{\mathrm{root}})$.
Transporting both the differential basis and the coordinates by $B$
preserves every matrix entry (`fixedTransport`, `eval_transport`).
Thus `sourceDet` gives squared determinant $uD$ for a unit $u$ of $R$.

## The normalized algebra

The kernel of $\pi$ is open. By `tameFactorization`, the monodromy
field has degree $e=|\operatorname{im}\pi|$ invertible in $K$.
The tame Laurent coordinates give a parameter $s$ with $s^e=t$ and
integral basis $1,s,\ldots,s^{e-1}$. Choose a primitive $e$-th root
$\zeta$ and an inertia element $\sigma$ acting by $s\mapsto\zeta s$.
Then $g=\pi(\sigma)$ generates the image and has order $e$.

`cyclicProjection` reduces the branch descent condition to the single
generator. If $\pi(\tau)=g^j$, surjectivity and equivariance of the
branch projection imply that $\tau$ and $\sigma^j$ act alike on every
branch integer. Iterating the generator condition therefore gives the
full inertia condition, so the orbit description of $C$ applies.

In a cyclic eigenbasis of $V$, a vector with eigenvalue $\zeta^{-i}$
contributes a row scaled by $s^i$, where $0\le i<e$. The invariant
pairing makes inverse eigenvalues occur with equal multiplicities.
Hence twice the sum of the exponents is $e$ times the number of
nonfixed basis vectors, including the contribution from $i=e/2$
when $e$ is even. The change to the common basis contributes a unit.
Applying `OrbitProjection.det_invariantBasis_sq` in `normalizedDet`
gives squared determinant $v t^m$ with $v\in R^\times$ and
$m=\dim_K V-\dim_K V^g$. Since $g$ generates the inertia image,
`fixedSpace_zpowers` identifies $m$ with the cameral conductor.

## Comparing the determinants

As $p$ factors through $q$, the source rows are obtained from the
target rows by left multiplication by the transpose of the matrix of
$F$. The inclusion $R\to\Omega$ is injective, so in $R$ we have

$$
(\det F)^2 v t^m=u D.
$$

Here $D\ne 0$ by generic regularity. Thus `order_of_evaluationRows`
gives injectivity of $F$ and the equality of orders.
By `powerSeriesIndex`, the cokernel is finite-dimensional over $K$
of dimension $\operatorname{ord}_t(\det F)$. Since $|W|$ is invertible,
`lieDefectEquiv` identifies this cokernel with
$((C/\operatorname{im} A)\otimes_K V)^W$. Consequently

$$
2\dim_K\bigl((C/\operatorname{im} A)\otimes_K V\bigr)^W
  +m=\operatorname{ord}_t D.
$$

`CameralNormalization.cameralNormalization` supplies finiteness of $A$
over $R$ and the branch at each lift with free orbit.
`cameralMonodromyOfRegularArc` supplies one lift with free
orbit to prove finiteness of the defect. The calculation in `at_branch`
then gives the identity for every lift and every free-orbit witness.
