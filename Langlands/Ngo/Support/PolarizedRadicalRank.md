# Polarized homology on each affine dimension stratum

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.1.4–5 (pp. 111–112), defines the Tate sheaf using normalized compact homology of the neutral component. The polarization singles out the affine part as its radical. `PolarizedRadicalRankStatement` isolates the resulting numerical formula and gives a criterion for checking it using only rational fibres.

Let \(K\) be algebraically closed and algebraic over a finite field, with \(\ell\) invertible. Take a separated base of finite type over \(K\) and a smooth, quasi-compact, separated commutative group \(P\) over it of relative dimension \(d\). Use an alternating coefficient pairing on ordinary degree \(-1\) of the normalized relative homology of \(P\).

`HasRationalChevalleyModels` requires every \(K\)-rational fibre to be geometrically connected. On each such fibre it specifies the existence of a geometric Chevalley quotient of dimension \(e\) for which the following hold.

* The radical equals the kernel of the homology push to the quotient under the comparisons of `HasRationalRadical`.
* For each ample line bundle on the quotient, some trivialization of the twist makes the \(e\)-th power of its first Chern class nonzero.

The group can thus be taken to be the neutral component in the geometric application. The Chern condition is an explicit input to the first homology computation of `RationalRadicalRankStatement`.

At every point \(x\) of affine dimension \(\delta\), the geometric stalk admits a surjection with kernel the radical and finite dimensional target of dimension \(2(d-\delta)\). Every such radical projection has this finiteness and dimension. Indeed the abelian dimension on the rational fibres of the stratum is \(d-\delta\), and `RadicalRankClosedTestStatement` transfers the rank calculation within that locally closed stratum. The statement concerns the rank and makes no assertion about a splitting varying with \(x\).
