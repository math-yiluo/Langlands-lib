# Descent from the pointed anisotropic opens

`Langlands.Ngo.Hitchin.pointedAnisotropic` proves
[`PointedAnisotropicStatement`](PointedAnisotropic.md). The model is Ngô's
construction in [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
§5.4.7 (p. 97) and §6.1 (p. 104). Vanishing of fixed vectors selects the
pointed strata, and varying the mark gives an open on the generically
regular base. In the application this open detects finiteness of the Picard
component group. The Lean theorem takes the comparison on geometric points
as a hypothesis and allows any subset $L$ of an integral surjective quotient
$D$ satisfying that comparison.

## The cover by fixed marks

Write $Y=A^\heartsuit$ for the generically regular open and $A_x$ for
`regularAt` at a fixed rational mark $x$. By `pointed_toral_isPullback`,
the map from the pointed scheme $P_x$ to $A_x$ is a base change of the
toral morphism $\pi$, so it is surjective. Evaluation on $A_x$ factors
through the regular open `rs`. Cancelling the pullback square defining the
restriction of $\pi$ shows that $P_x\to A_x$ is also a base change of
$\pi|_{\mathrm{rs}}$, hence étale. Its composite $p_x$ with the open
immersion $A_x\to Y$ is étale and has image $A_x$ in $Y$.

To see why the $A_x$ cover, put $V=\bigcup_x A_x$ and let $W$ be the
regular open in $A\times_k X$. If some point of $Y$ were outside $V$,
then $W\cap\operatorname{pr}_A^{-1}(A\setminus V)$ would be nonempty by
the definition of $Y$. This subset is locally closed. The family is locally
of finite type over $k$ by smoothness of $X$ and local finite type of $A$,
so it is Jacobson. The subset therefore contains a point closed in the
family. Since $k$ is algebraically closed, `pointOfClosedPoint` represents
it by a $k$-point $q$. Let $x=\operatorname{pr}_X q$. The two projection
identities for the fibre product show that applying the fixed section at
$x$ to $\operatorname{pr}_A q$ recovers $q$. Regularity of $q$ now puts its
parameter in $A_x\subseteq V$, a contradiction. This argument covers all
points of $Y$, including those with transcendental residue fields.

## Descent and the restricted strata

For a point $z$ of $P_x$, the spectrum of an algebraic closure of
$\kappa(z)$ supplies a geometric point above $z$. Applying the comparison
there identifies $p_x^{-1}(r^{-1}(L))$ with the union of strata whose
second subgroup $W_i$ has vanishing invariants. If $j\le i$, monotonicity
gives $W_j\subseteq W_i$, so every vector fixed by $W_i$ is fixed by $W_j$.
Thus the excluded indices form a lower set. Their union of strata is closed
by `FrontierStratification.isClosed_preimage_iff`.

The maps $p_x$ are open and jointly surjective. Consequently
$$
r^{-1}(L)=\bigcup_x p_x\bigl(p_x^{-1}(r^{-1}(L))\bigr)
$$
is open. The integral map $r$ is closed, and surjectivity gives
$r(Y\setminus r^{-1}(L))=D\setminus L$. Hence $L$ itself defines the
required open of $D$.

On each pointed inverse image $U$, `restrictStrata` uses the subtype of
selected indices with its inherited order and labels each point by its
original label in that subtype. Every selected stratum lies entirely in
$U$, so its preimage under the open embedding is nonempty and irreducible.
Local closedness follows by continuity. Preimage along the open embedding
commutes with closure, so the original frontier equality restricts to the
equality for the inherited order. The order isomorphism in
`RestrictsToIndices` is the identity.

The source is `ngo-2010-fundamental-lemma-published`, Publ. Math. IHÉS
**111** (2010), with PDF SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
