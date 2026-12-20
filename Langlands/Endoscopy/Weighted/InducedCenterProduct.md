# The induced product of fixed centres

This is a coroot calculation for the stable and endoscopic splitting of
Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Lemma 16.14 (p. 154). It treats full
fixed centres, including components. The proof uses divisibility of
complex characters on a permutation basis.

Write $Z_\rho(S)$ for the fixed centre of the Levi and $Z_\rho(R)$ for
that of a larger system. Take `AdaptedCoroots` for this inclusion, with
basis $v_j$ of the integral coroot lattice of $R$ permuted by the finite
group $\Gamma$. A subfamily spans the coroot lattice of $S$.

For $t\in Z_\rho(S)$ and $n>0$, `AdaptedCoroots.root_mod` constructs
$u\in Z_\rho(S)$ with $t/u^n\in Z_\rho(R)$. Choose one
$|\Gamma|n$-th root for each complex unit, choosing $1$ for $1$. Assign
to $v_j$ the chosen root of $t(v_j)$. By integral linear independence
and divisibility of the complex units this assignment extends to a
character on the entire cocharacter lattice. Multiply its Galois
translates to get $u$. The prescribed values were constant on orbits,
so $u(v_j)$ is the $|\Gamma|$-th power of the chosen root. It is trivial
on the Levi subfamily and its $n$-th power matches $t$ on all the $v_j$.
Both assertions pass to the respective spans.

It follows that any finite-index subgroup of $Z_\rho(S)$ containing
$Z_\rho(R)$ equals $Z_\rho(S)$. Indeed, take $n$ to be its index, so
that it contains both $u^n$ and $t/u^n$. This is `eq_of_finite`.

`RootInduction.Cuts.Adapted` asks for such bases at every admitted
system. Given the original product $Z_A Z_B=Z_\sigma(M)$, the product
of the induced cut centres contains $Z_\sigma(M)$ and $Z_\rho(R)$.
The first inclusion gives finite index in $Z_\rho(S)$ by ellipticity
of the induction. The second gives equality by the preceding argument.
`induced_product` thus holds even without a presence test on the cuts.
`centers_of_adapted` combines this with the original finite intersection
condition for use in the splitting theorem.
