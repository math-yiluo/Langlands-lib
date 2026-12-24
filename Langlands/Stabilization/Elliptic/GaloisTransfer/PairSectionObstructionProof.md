# The obstruction from an involutory lift

`GaloisTransfer.pairSectionObstruction` proves [PairSectionObstructionStatement](PairSectionObstruction.md). The theorem takes a homomorphic section of the embedded extension of a `GaloisEllipticTriple` as an explicit hypothesis; these triples do not supply one. The rational unitary example in the statement page is a paper application.

## Individual lifts

Write $a$ for the choice in the prescribed stable class, $x$ for the admissibility witness and $U=M.\mathrm{embed}(a,u)=xsx^{-1}$ for the image of the endoscopic element given by `ComesFrom`. Let $d$ be the central cocycle. For every $(h,\sigma)$ in the endoscopic subgroup, `conjugate_by_lift` uses `D.conj` to obtain $hsh^{-1}=d(\sigma)^{-1}s$. Centrality allows $d(\sigma)$ to pass through $x$. By `embed_galois_conj_s` the result is
$$
 (xhx^{-1})U(xhx^{-1})^{-1}=M.\mathrm{embed}(a,u\circ \sigma^{-1}).
$$
This argument uses only individual lifts. The specified action on the lattice makes the right side $U^{-1}$.

## Where the section enters

`section_lift` evaluates the given section at $\sigma$ and conjugates the resulting lift by $x$. This gives $(w,\sigma)\in L$ with $w^2=1$, since the section preserves multiplication and $\sigma^2=1$.

The [matrix calculation](../PairSectionObstructionProof.md) applies to any lift of order dividing two. `PairSection.central_of_lift` writes $wr^{-1}=\rho(g)$, using the two equal projections and the range of $\rho$. Since both matrices square to one, $r\rho(g)r^{-1}=\rho(g)^{-1}$ and hence $\theta(g)=g^{-1}$. In `central_of_pinned_inv` this identity gives $g^2=\det(g)I=g\operatorname{adj}(g)$. Cancellation yields $g=\operatorname{adj}(g)$. The explicit adjugate formula in degree two makes the diagonal entries equal and each off-diagonal entry equal to its negative, hence zero. Thus $g$ is scalar.

In particular $wr^{-1}$ commutes with $U$. As $wUw^{-1}=U^{-1}$, the same holds for $r$. Write $U=\rho(v)$ and repeat the adjugate argument for $v$. Thus $U$ is central in the ambient dual group. By `toScDual_eq_one_of_central` its torus coordinate restricts trivially to the preimage lattice. The last equality in `ComesFrom` identifies this restriction with the given $\kappa$.
