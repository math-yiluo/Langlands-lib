# Recovering the final pairing by descent

`Langlands.Endoscopy.CoTempered.starDistributionFactors` proves `StarDistributionFactorsStatement`, a conditional reduction for the ordinary and twisted comparisons of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix C, Lemma C.3.1, Proposition C.4.1 and Corollary C.4.2](https://arxiv.org/abs/2410.13504v3). It assumes `StarDistributionDescentStatement`, `StarDerivativeBoundStatement` and `StarSplitDerivativeStatement`. Given a family $Z$ satisfying `Step` at orders greater than one, the theorem normalizes every factor in $Z$ and constructs a single recursive set of scalar data for all the ordinary transfers between factors in $Z$.

The central issue is that `Transfer.source` gives an ambient vector realizing the initial pairing, while `Transfer.target` supplies a formula **if** a vector realizes the final pairing. The proof constructs that vector by taking the highest divided power of the ordinary operator on the source vector.

## Notation

For a factor $B$ (a `StarJacquetFactor`) write $k_B$ for the number of selected copies, $F_B$ for the complex extension `complexEnd` of its operator, restricted to the stable subspace $V_B$, and $\Sigma_L,\Sigma_M\in V_B$ for the source and target packet vectors `packet`. The twisted transfer $T_B$ is injective and intertwines $F_B$ with the twisted operator $K_B$. Divided powers are $X^{(n)}=X^n/n!$ (`divided`). The factor is *valid* (`Valid`) if $\varepsilon_B=1$ and its coefficient map $D_B$ is a `StableDerivative` with scalar one.

## Facts about one factor

`StableSubspace.diagram` turns the factor into a `TwistedJacquet` calculation (`twisted`), with the next rank read in the whole ambient space. Injectivity and intertwining for $T_B$ give the following identities in $V_B$.
$$F_B^{(k_B)}\Sigma_L=\varepsilon_B\Sigma_M,\qquad F_B^{(k_B+1)}\Sigma_L=0 .$$
The second identity, read in the ambient space, is `vanishing`. Reading the first in the target rank gives `stableSum`, $\sum_a D_B(\pi_a)=\varepsilon_B\cdot\mathbf 1_M$, where $\mathbf 1_M$ is the packet vector of $M$ at the trivial character.

If $B$ is valid, `datum` is its `ScalarDatum` with $\varepsilon=1$. The same twisted calculation restated with scalar one is `normalized`, and `TwistedJacquet.side` makes it a `StableSide` (`side`). Its space is $V_B$, its operator $F_B$, its start $\Sigma_L$, and its finish is $\Sigma_M$ (`finish_eq`).

## The diagram on functions of tests

`StarDistributionFactors.Transfer.diagram` builds a `JacquetDiagram` from a `Transfer` between valid factors $n,m$. For each test $j\in R$ we have an evaluation $e_j$ on the space $\mathbb C[U]$ of finitely supported vectors and a bilinear pairing $b_j$ on $V_n\times V_m$. Collect these coordinates into maps with values in the space $\mathbb C^R$ of all functions on tests.
$$E(w)(j)=e_j(w),\qquad \mathcal T(p,q)(j)=b_j(p,q).$$
Here $E$ is `LinearMap.pi` applied to the evaluations. For fixed $p$, `tensor` uses `LinearMap.pi` on the maps $b_j(p,-)$, and linearity in $p$ follows at each coordinate. Write $J$ for the complex extension of the ordinary operator on $\mathbb C[U]$.

1. `descent` requires a common finite expansion for each test on any finite list of ambient basis vectors and stable pairs. By `StarDistributionDescentStatement`, one operator $K$ on $\mathbb C^R$ then satisfies both $KE=EJ$ and
   $$K\mathcal T(p,q)=\mathcal T(F_np,q)+\mathcal T(p,F_mq).$$
   The second equation is `DividedTransfer.Compatible`. Induction on powers followed by scaling gives $K^{(k)}E=EJ^{(k)}$ for all $k$ (`intertwine`).
2. `separates` says $E$ is injective. So $E$ has a linear left inverse $r$, with $r(E(w))=w$ for all $w$.
3. The diagram takes the space $\mathbb C^R$ and operator $K$, inputs $\pi\mapsto E(\delta_{s(\pi)})$, the output $\mathrm{pr}_a\circ r$, where $\mathrm{pr}_a$ is restriction to the target rank, and the transfer $\mathcal T$. The order counts are those of the transfer.
4. *Derivative.* With $k=|\mathrm{copies}|$,
   $$\mathrm{pr}_a\, r\, K^{(k)}E(\delta_{s(\pi)})=\mathrm{pr}_a\, r\, E\,J^{(k)}\delta_{s(\pi)}=\mathrm{pr}_a\,J^{(k)}\delta_{s(\pi)},$$
   which is the coefficient `coeff F k s a π` by `project_divided`.
5. *Source.* Put $v=\sum_i\langle x,\pi_i\rangle\,\delta_{s(\pi_i)}$, where the pairing uses the class of $x$ modulo the central relations. The hypothesis `source` gives $\mathcal T(\Sigma_{L_n},\Sigma_{L_m})=E(v)$ coordinate by coordinate, and linearity of $E$ gives the weighted sum of inputs.
6. *Final pair.* The selected copies split into $k=k_n+k_m$ by the negative and positive counts. Then
   $$E(J^{(k)}v)=K^{(k)}\mathcal T(\Sigma_{L_n},\Sigma_{L_m})=\mathcal T\bigl(F_n^{(k_n)}\Sigma_{L_n},F_m^{(k_m)}\Sigma_{L_m}\bigr)=\mathcal T(\Sigma_{M_n},\Sigma_{M_m}).$$
   The middle equality is `DividedTransfer.Compatible.highest`. Both next divided powers vanish (`StableSide.above`), so only the term of bidegree $(k_n,k_m)$ can survive in total degree $k$. The factorials in the divided powers cancel the binomial coefficient. The last equality uses `StableSide.highest` with both scalars equal to one.
7. *Target.* With $w=J^{(k)}v$, `finish_eq` identifies the final pair in step 6 with the two target packets, giving $b_j(\Sigma_{M_n},\Sigma_{M_m})=e_j(w)$ for every $j$. This proves the premise of `target`. The diagram outputs $\mathrm{pr}_a\,r\,E(w)=\mathrm{pr}_a(w)$ on that pair. For every test $f$ supported at $y+Q.\mathrm{sArthur}$ its realization therefore equals the component index of the target group times `S.distribution Q M (y + Q.sArthur) f`.

The left inverse $r$ is only applied to vectors in the image of $E$, so it need not commute with the operators.

## From comparisons to vectors

`JacquetDiagram.comparison` uses `support_shift` and `distribution_shift` to pass from the shifted target formula to a comparison on tests supported at $y$. The factor multiplying the target sum is $\varepsilon_n\varepsilon_m=1$ for the two normalized scalar data.

`Step.vector` assumes $\det y=\det x$ and the resulting equality between the weighted value of $D_B$ at $x$ and $\sum_j\langle y,\sigma_j\rangle\,\Theta_{\sigma_j}$ on tests supported at $y$. It proves the formal vector identity
$$\sum_a\langle x,\pi_a\rangle\,D_B(\pi_a)=M.\mathrm{packetVector}([y]),$$
by injectivity of realization (`realize_injective`, from `independent`). Outside the full even orthogonal case every test is supported. In the full even orthogonal case `TwistComparison` splits a test into a part on the component $\det y$ and a part on the other component. The first part is supported. On the second part the target sum vanishes by the determinant-twist action on $M$. The source sum vanishes by the action on $L$ and the commutation of $D_B$ with the twists, using $\det x=\det y$.

## Every factor is valid

`normalizedFamily` proves that every $A\in Z$ is valid, by strong induction on $k=k_A$.

- For $k\le1$, `TwistedJacquet.positive_sign` and `TwistedJacquet.stable_small` give validity from the assumed sign.
- For $k>1$, `Step` supplies a cuspidal partner $G$ of the operator. `StarDerivativeBoundStatement`, applied to `vanishing` and the multiplicity-one source, gives the packet bound $\sum_a (F^k\delta_{s(\pi_a)})(q)\le k!$. `StarSplitDerivativeStatement` then concludes $\varepsilon_A=1$ and the stable derivative with scalar one. Its inputs are the nonempty copies, the distinct pairings, the multiplicity-free target and its occurrence, this bound and `stableSum`, together with a vector identity for each $x$ having exactly one negative selected copy. For such $x$, `Step.split` gives $y$ with $\det y=\det x$ and a `Transfer` from factors $n,m\in Z$ of orders $1$ and $k-1$. Both orders are less than $k$, so $n$ and $m$ are valid by induction. The diagram above and `JacquetDiagram.comparison` give a `SplitComparison` with $\varepsilon_n\varepsilon_m=1$, and `Step.vector` gives the identity at $y$.

## The recursive set and the outer diagrams

`dataSet` is the set of the scalar data `datum` of the valid members of $Z$. `recursion` checks `ScalarDatum.Recursion`. Independence and the twist data come from `Step`. For the split, pick a selected copy $j$, which exists since $k>1$. The generator `e j` has exactly one negative selected copy, so `Step.split` gives a transfer. Its diagram gives the required `SplitComparison`. Finally every outer `Transfer` between members of $Z$ yields a `JacquetDiagram` between their scalar data by `Transfer.diagram`, whatever its negative and positive counts.
