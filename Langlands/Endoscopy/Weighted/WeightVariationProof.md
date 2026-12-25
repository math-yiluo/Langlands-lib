# Proof of the first variation of the chamber weight

`Langlands.Endoscopy.Weighted.ChamberWeight.weightVariation` proves
[`WeightVariationStatement`](WeightVariation.md), the conjunction of
`ChamberBoundaryStatement` and `FirstVariationStatement`. The route is the one
sketched on that page (Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5). It uses the regular line formula `rayFormula`
of [the chamber weight proof](ChamberWeightProof.md) and the face
combinatorics of [`GMFamiliesFaces`](../../LinearAlgebra/GMFamiliesFaces.md).

Throughout, $V$ is `relativeSpace R a` $=\mathfrak a\cap\mathfrak a_G^\perp$,
$n=\dim V$, and for a chamber $P$ the vectors $v_j$, $j\in$ `simpleRoots a P`,
are its simple vectors. By `chamberBasis` they form a basis of $V$, so
$n$ is the number of simple roots (`finrank_relative_eq_card`).

## Ray faces of a chamber

For a face $Q\subseteq P$, `finrank_faceSpace_add_card` gives
$\dim\mathfrak a_Q+|\mathrm{faceIndices}(P,Q)|=\dim\mathfrak a$. The face space
is the central space of the Levi roots of $Q$ (`faceSpace_eq_centralSpace`),
and `Submodule.finrank_add_inf_finrank_orthogonal` splits $\mathfrak a$ into
that central space and its relative space. Hence the relative rank of the
Levi system of $Q$ is $|\mathrm{faceIndices}(P,Q)|$
(`finrank_relative_leviRoots`). So $Q$ is in `rayFaces` exactly when
`faceIndices a P Q` omits one simple root $i$. Every such set is attained
(`exists_faceIndices`, giving `exists_rayFace_erase`), every ray face of $P$
has this form (`exists_erase_of_rayFace`), and `faceIndices_subset_iff`
shows that `faceIndices` determines the face (`eq_of_faceIndices_eq`). Thus
$i\mapsto Q_i$ is a bijection from simple roots of $P$ onto the ray faces
contained in $P$.

## Unit rays

`exists_unitRays`: a face is `posSet R q` for some $q\in\mathfrak a$. Subtract
the projection of $q$ to the central space. This keeps the point in
$\mathfrak a$ (`centralSpace_le_of_isLeviSpace`), puts it in $V$, and does not
change the positive set, since roots vanish on the centre. It is nonzero: the
empty face has Levi roots $R$ and so is not a ray face. Normalize it.

For a unit vector $N$ in $V$ with positive set $Q_i$, `mem_faceIndices_posSet`
and `inner_nonneg_simpleRoots` give $\langle v_j,N\rangle=0$ for $j\ne i$ and
$\langle v_i,N\rangle>0$ (`inner_unitRay`).

## The linear form

`exists_regular_point` applies `exists_isRegular` in $V$ to the finite set of
all simple vectors of all chambers. Each simple vector lies in $V$
(`span_simpleRoots_eq`) and is nonzero (`simpleRoots_independent`), so its
restriction to $V$ is nonzero (`restrictedRoot_eq_zero_iff_forall_inner`). The
regular point $p\in V$ therefore pairs nontrivially with every simple vector.
`exists_form` takes $\Lambda(y)=\langle p,y\rangle$.

Any `thetaOf` of an injective subfamily of simple vectors is then nonzero:
the Gram volume is positive by linear independence (`gramVolume_pos_iff`) and
every factor $i\Lambda(v_j)$ is nonzero (`thetaOf_ne_zero_of_injective`). This
gives $\Lambda\in$ `weightRegular R a` (`mem_weightRegular_of_ne`). For a face
$Q$ and a chamber $S$ of its Levi system, $Q\cup S$ is a chamber
(`union_mem_parabolics`) with $(Q\cup S)\cap R_Q=S$
(`union_inter_leviRoots_left`), and `theta_inter_leviRoots` writes
$\theta_S$ as such a subfamily. So $\Lambda$ is regular for every Levi system
of a face (`mem_weightRegular_leviRoots`).

## The boundary identity

`gramVolume_omit_mul`: let $b$ be a basis of an inner product space and $N$ a
unit vector orthogonal to all $b_j$, $j\ne i$. Then the Gram volume of
$(b_j)_{j\ne i}$ times $|\langle N,b_i\rangle|$ is the Gram volume of $b$.
Replacing $b_i$ by $N$ multiplies the volume by $|b^*_i(N)|$
(`gramVolume_update_basis`). The new family splits orthogonally into $N$ and
the rest (`gramVolume_sumElim_of_orthogonal`). Expanding $N$ in the basis
gives $b^*_i(N)\langle N,b_i\rangle=\langle N,N\rangle=1$. Applied to
`chamberBasis` and $N=N_{Q_i}$ this is `gramVolume_erase_mul`:
$\mathrm{vol}((v_j)_{j\ne i})\,\langle v_i,N_{Q_i}\rangle=\mathrm{vol}(v)$.

`inv_thetaOf_erase` writes $\theta_{P\cap R_{Q_i}}(\Lambda)^{-1}$, via
`thetaOf_inv`, as $\mathrm{vol}((v_j)_{j\ne i})\prod_j(i\Lambda(v_j))^{-1}$
times $i\Lambda(v_i)$. `eq_sum_unitRays` shows
$p=\sum_i \frac{\langle v_i,p\rangle}{\langle v_i,N_{Q_i}\rangle}N_{Q_i}$:
the difference lies in $V$, the span of the $v_j$, and is orthogonal to every
$v_j$. Hence $\Lambda(y)=\sum_i
\frac{\Lambda(v_i)}{\langle v_i,N_{Q_i}\rangle}\langle N_{Q_i},y\rangle$ for
every $y\in\mathfrak a$. `chamber_boundary` reindexes the sum over ray faces in
$P$ by simple roots and combines these three facts with
$\theta_P(\Lambda)^{-1}=\mathrm{vol}(v)\prod_j(i\Lambda(v_j))^{-1}$.

## The derivative

Signed heights are orthogonal sets (`isOrthogonalHeights_of_signedHeight`):
each of $-U$ and $-V$ changes across a wall by a multiple of the wall's
vector, so $U-V$ does too. Orthogonal sets are closed under
$H+sK$ (`isOrthogonalHeights_add_smul`), so
`isFamily_heightFamily_of_orthogonalHeights` makes every $e^{-i\Lambda(H_P+sK_P)}$
a $(G,M)$-family. Then `rayFormula` gives, for every real $s$,

$$
\mathrm{twistedWeight}(H+sK)=\frac1{n!}\sum_P
\frac{\bigl(-i(\Lambda(H_P)+s\Lambda(K_P))\bigr)^n}{\theta_P(\Lambda)} ,
$$

a polynomial in $s$, differentiated termwise (`HasDerivAt.fun_pow`,
`HasDerivAt.ofReal_comp`).

If $n=0$ there are no ray faces and the factor $n$ makes the derivative $0$.
If $n=m+1$, the derivative is
$-\frac1{m!}\sum_P g_P^m\, i\Lambda(K_P)\,\theta_P(\Lambda)^{-1}$ with
$g_P=-i\Lambda(H_P+tK_P)$. `chamber_boundary` at $y=K_P$ replaces
$i\Lambda(K_P)\theta_P^{-1}$ by
$\sum_{Q\subseteq P}\langle N_Q,K_P\rangle\theta_{P\cap R_Q}^{-1}$. As
$N_Q$ lies in the face space (`mem_faceSpace_posSet`), the self-adjointness of
the orthogonal projection gives $\langle N_Q,K_P\rangle=\langle N_Q,k_Q\rangle$.
After exchanging the sums (`Finset.sum_comm'`) the inner sum over chambers
$P\supseteq Q$ is $m!$ times `onFace R a (H + t • K) Q`
(`onFace_eq_sum`). This follows from `rayFormula` for the Levi system of $Q$,
which is a root set with Levi space $\mathfrak a$ of relative rank $m$
(`isRootSet_leviRoots`, `isLeviSpace_leviRoots_of_mem_faces`, `isFamily_union`),
and `cQM_eq_sum_chambers`. The proof `first_variation` assembles these steps.
