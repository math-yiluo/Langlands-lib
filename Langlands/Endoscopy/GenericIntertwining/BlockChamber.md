# Specialization of the GL coefficient identity from a chamber

This is the analytic step of the reduction in AGIKMS v3, §§2.1–2.3, on the $p$-adic GL block models. Let $X$ consist of the two rational operator families $J,R$ and their pair data as in `BlockLine.Operators`. For a permutation $w$, let $I$ be its inversion set. `Chamber w c s` means that $\Re(s_i-s_j)>c$ for every $(i,j)\in I$. The condition also makes sense when $I$ is empty.

`X.ChamberEquation Ω Ω'` assumes that, for some $c$, every actual signed intertwining integral in this chamber satisfies
\[
 \Big(\prod_{(i,j)\in I}\gamma_{ij}(s_i-s_j)\Big)\Omega'_{ws}(J_s f)=\Omega_s(f).
\]
Here `pairGamma` forms the polynomial expression with the original and dual pair polynomials and the epsilon data of $X$. Each evaluation of a functional uses `BlockModels.source` for its own induced space.

`ChamberEquation.scaled` assumes irreducible tempered blocks and `JacquetFamily` for both functionals. It proves `ValueEquation` at zero on the actual induced vectors, namely
\[
 \Big(\prod_{a\in I}\mathrm{blockRatio}(a)\Big)\Omega'_0(R_0 f)=\Omega_0(f).
\]
The two families can use different inducing functionals. Any compatibility they need for the integral identity belongs to the hypothesis `ChamberEquation`.

The proof uses the direction $d_i=-i$, with indices starting at zero. On this line a sufficiently large positive real parameter satisfies the inequalities for the larger of the two bounds from `ChamberEquation` and the unnormalized presentation. Continuity and finiteness give a deleted complex neighborhood on which all inequalities persist. `on_line` uses the integral formula there and cancels the two tensor reindexings. The finite product may be listed in any order without repetition.

For the source use Jacquet continuation from its initial region. For the target use analyticity on flat sections along the permuted direction $wd$. The initial region of the source need not coincide with the neighborhood used for the integral identity. `lineOfJacquet` supplies meromorphic evaluation of $J$ and continuity of the normalized evaluation at zero. `Operators.scaled` then gives the normalized comparison on the section models. The proof passes back to induced vectors by canceling the tensor maps and evaluating the parameter at zero.

`ChamberEquation.stable` and `ChamberEquation.twisted` apply the pair product identities for ordinary matching and reversed pinned matching, respectively. Under either matching the scalar is one. The twisted version uses `pinnedPairTransport` for the continuous involution of the local field.
