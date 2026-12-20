# Signed block lifts in split Sp and odd SO

`Langlands.Endoscopy.Tempered.splitBCSignedLift` proves
[`SplitBCSignedLiftStatement`](SplitBCSignedLiftStatement.md). Let
\(G\) be \(\mathrm{Sp}_{2n}(F)\) or \(\mathrm{SO}_{2n+1}(F)\), let \(c\) be
cuts of rank \(n\), and let \(D=(\sigma,e)\) be a width-preserving signed
permutation of the blocks of \(c\). The proof builds an element
\(\mathrm{rep}\in G\) such that

\[
 \mathrm{rep}\,L(a,h)\,\mathrm{rep}^{-1}=L(D\cdot a,h)
\]

for every Levi element \(L(a,h)\). Here \(L\) is the Levi embedding
`LeviBlocks.leviEquiv` and \(D\cdot a\) is `SignedBlocks.act`. A
`GenericIntertwining.Lift` from the parabolic to itself asks only that
conjugation by its representative carry the Levi subgroup exactly onto
itself, and this follows. The element \(\mathrm{rep}\) is the inverse of a
monomial matrix \(V\), written in the Levi coordinates of
[`SplitBCLeviProof`](../Classical/SplitBCLeviProof.md).

## Levi coordinates

`SplitBC.LeviBlocks.Coord b c` is the sum of the cells \(\langle k,i\rangle\)
of the blocks, the coordinates of the smaller group of rank
\(n-c.\mathrm{last}\), and the dual cells. `cellPos` places these
coordinates among the standard ones, and `cellSwap` exchanges a cell with
its dual cell, which `cellPos_swap` identifies with the reflection
\(x\mapsto \mathrm{rev}\,x\). By `leviHom_apply`, the matrix of \(L(a,h)\)
in these coordinates is `coordMatrix`. It has the block matrices \(a_k\) on
the cells, \(h\) in the middle, and the transposed inverse blocks on the
dual cells.

## The monomial matrix

The permutation `rho D b` of the Levi coordinates records, for each output
coordinate, the input coordinate that it reads. It fixes the middle
coordinates. For a block \(k\) with \(e_k=0\) it sends the cell
\(\langle k,i\rangle\) to \(\langle\sigma(k),i\rangle\) and the dual cell to
the dual cell. For a block with \(e_k\neq 0\) it sends the cell
\(\langle k,i\rangle\) to the dual cell \(\langle\sigma(k),\mathrm{rev}\,i\rangle\),
and the dual cell \(\langle k,i\rangle\) to the cell
\(\langle\sigma(k),\mathrm{rev}\,i\rangle\). The index \(i\) is transported
along the equality of widths \(d_{\sigma(k)}=d_k\). In the Lean file,
`rho` is the involution `flipFun`, which performs the exchange and
reversal on blocks with nonzero sign, followed by `cellPerm`, which moves
blocks along \(\sigma\). `rho_swap` shows that `rho` commutes with
`cellSwap`.

The coefficients `coeff` are \(1\) except on blocks with \(e_k\neq0\). There
the cell \(\langle k,i\rangle\) has coefficient \((-1)^i\), and the dual cell
\(\langle k,i\rangle\) has coefficient \(\varepsilon(-1)^i\). The sign
\(\varepsilon\) is `formSign`, equal to \(-1\) for \(\mathrm{Sp}\) and to
\(1\) for odd \(\mathrm{SO}\).

For a unit \(\delta\), `mono D b F δ` is the matrix
`SelfDualWeyl.monomial` that sends the basis vector of each output
coordinate \(x\) to \(\delta\,\mathrm{coeff}(x)\) times the basis vector of
\(\rho(x)\). `mono_cellPos` gives its entries in Levi coordinates.

## Conjugation

The key identity `coord_rho` states, for all Levi coordinates \(z,v\),

\[
 \mathrm{coordMatrix}(a,h)_{\rho z,\rho v}\,\mathrm{coeff}(v)
 =\mathrm{coeff}(z)\,\mathrm{coordMatrix}(D\cdot a,h)_{z,v}.
\]

It is proved by cases on the three kinds of coordinate for \(z\) and
\(v\). Entries between different blocks, or between a block and the
middle, vanish on both sides. On blocks with \(e_k=0\), both sides are the
same entry of \(a_{\sigma(k)}\). On blocks with \(e_k\neq0\), the action
applies the pinned inverse transpose
\(\theta(g)=J'(g^{-1})^{t}J'^{-1}\) of
[`Shimura.KottwitzDual.twist`](../../Shimura/Unitary/KottwitzDualGroup.md),
whose entries `twist_apply_apply` computes:

\[
 \theta(g)_{ij}=(-1)^i\,(g^{-1})_{\mathrm{rev}\,j,\,\mathrm{rev}\,i}\,(-1)^j.
\]

These entries match the transposed inverse blocks on the dual cells, and
the inverse of \(\theta(g)\) is computed in the same way, by
`act_inv_apply_of_ne_zero`. The remaining signs are compared by the
parities of \(i\) and \(j\). Because \(V\) is monomial, each entry of
\(L(a,h)V\) and of \(V\,L(D\cdot a,h)\) is a single product, and
`coord_rho` gives `leviHom_mul_mono`:

\[
 L(a,h)\,V=V\,L(D\cdot a,h),\qquad\text{so}\qquad
 V^{-1}L(a,h)\,V=L(D\cdot a,h)
\]

by `mono_inv_conj`.

## The form and the determinant

`mono_mem_ofForm` shows that \(V\) preserves the form `gram b n F` when
\(\delta^2=1\). It applies `SelfDualWeyl.monomial_transpose_mul_mul`. That
lemma needs a permutation of the standard coordinates commuting with
\(\mathrm{rev}\), which follows from `rho_swap`. It also needs the
coefficient condition
\(c(y)\,c(\mathrm{rev}\,y)\,s(\sigma y)=s(y)\) for the signs
\(s\) = `gramSign`. These signs are \(1\) on the cells and
\(\varepsilon\) on the dual cells (`gramSign_blockPos`,
`gramSign_rev_blockPos`). The condition is `coeff_form`, which uses
\(\varepsilon^2=1\) and the parity of \(i\).

An isometry of the nondegenerate form has determinant \(\pm1\)
(`det_mul_self_of_mem_ofForm`). Let \(\Delta\) = `delta` be the determinant
of `mono D b F 1`, so \(\Delta^2=1\). By `SelfDualWeyl.det_monomial` the
determinant of `mono D b F Δ` is \(\Delta^{N}\cdot\Delta\), where \(N\) is the
dimension. For odd \(\mathrm{SO}\), \(N=2n+1\), so this determinant is
\(\Delta^{2(n+1)}=1\). For \(\mathrm{Sp}\), membership in the isometry group
is all that `points` requires. Hence `mono_delta_mem_points` shows that
\(V\) = `mono D b F Δ` lies in \(G\). The scalar \(\Delta\) does not change
conjugation. This also covers the case where the middle group has rank
zero.

## The lift

The theorem takes \(\mathrm{rep}=V^{-1}\). The identity above gives
\(\mathrm{rep}\,L(a,h)\,\mathrm{rep}^{-1}=L(D\cdot a,h)\), which is the
required formula for `w.levi`. By this formula, conjugation by
\(\mathrm{rep}\) maps the Levi subgroup into itself. For the converse
inclusion,
`act_surjective` shows that every family of blocks has the form
\(D\cdot a\). It undoes the twist (using `twist_twist`) and transports the
blocks along \(\sigma^{-1}\).

## Source

The statement and its derivation are those of
[`SplitBCSignedLiftStatement`](SplitBCSignedLiftStatement.md), which follows
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7,
§1.10, Lemma 6.3.1 and §D.2. There, a change of basis by the signed
antidiagonal on an exchanged pair of blocks realizes the pinned GL action.
The Lean proof carries this out directly with monomial matrices in the
Library's Levi coordinates.
