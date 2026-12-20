# The lattice of the integral model of split $\mathrm{SO}_{2n+1}$

This module describes the integral model `SplitBC.integralModel F b n` of
`Langlands.Endoscopy.Classical.SplitBCJacquetCell` as the stabilizer of a
lattice. For $\mathrm{SO}_{2n+1}$ it then proves the dyadic integrality facts
about isotropic vectors of that lattice. The groups are $\mathrm{Sp}_{2n}$ and
$\mathrm{SO}_{2n+1}$ in the antidiagonal realization of AGIKMS A.3.

## Lattices of invertible matrices

Let $F$ be a field, $O\subseteq F$ a subring and $S\in\mathrm{GL}_N(F)$.

- `scaledLattice O S` is the $O$-submodule $S\cdot O^N$ of $F^N$, defined as
  the vectors $v$ with $S^{-1}v\in O^N$ (`mem_scaledLattice`).
- `mulVec_mem_scaledLattice_iff`: $Sw\in S\cdot O^N$ if and only if
  $w\in O^N$.
- `units_mulVec_mulVec`: $A(Bv)=(AB)v$ for invertible $A$, $B$.
- `mulVec_mem_of_forall_mem`: a matrix with entries in $O$ maps $O^N$ into
  $O^N$. `forall_mem_of_forall_mulVec` is the converse, tested on the standard
  basis vectors.
- `conj_mem_integralSubgroup_iff`: $S^{-1}gS\in\mathrm{GL}_N(O)$ (the subgroup
  `GeneralLinearGroup.integralSubgroup (Fin N) O`) if and only if, for every
  vector $v$, $gv\in S\cdot O^N\iff v\in S\cdot O^N$.
  `conj_mem_integralSubgroup_iff'` states the same condition as: $g$ and
  $g^{-1}$ both map $S\cdot O^N$ into itself.

The proof of `conj_mem_integralSubgroup_iff` compares coordinates. If
$S^{-1}gS$ and its inverse $S^{-1}g^{-1}S$ are integral, write
$S^{-1}v=(S^{-1}g^{-1}S)(S^{-1}gv)$ and $S^{-1}gv=(S^{-1}gS)(S^{-1}v)$. For
the converse, apply the lattice condition to $v=Sw$ and to
$v=g^{-1}Sw$ for integral $w$.

## The integral model

Let $F$ be a p-adic field (`PadicField p`) with valuation ring $O$, and let
$S$ be `latticeScale b F`, the diagonal matrix of the integral model.
`mem_integralModel_iff` proves that $g\in G$ lies in `integralModel F b n`
if and only if $gv\in S\cdot O^N\iff v\in S\cdot O^N$ for every $v$. The
integral model is defined by $S^{-1}gS\in\mathrm{GL}_N(O)$, so this is
`conj_mem_integralSubgroup_iff` for this $S$.

## The odd lattice and its isotropic vectors

From here on, $F$ is a field with a valuation (`ValuativeRel F`) in which
$2\neq0$, $O$ is its valuation ring `(valuation F).integer`, and the
coordinates of $\mathrm{SO}_{2n+1}$ are $0,\dots,2n$ with reversal
$i\mapsto 2n-i$ (`val_rev_oddSO`). The middle coordinate $n$ is `oddMid n`,
fixed by reversal (`rev_oddMid`).

`latticeScale .oddSO F` multiplies the last $n$ coordinates by $2$ and fixes
the others (`latticeScale_inv_mulVec_apply` computes its inverse on a
vector). So `oddLattice F n`, defined as `scaledLattice O (latticeScale .oddSO F)`,
is

$$L=O^n\oplus O\oplus(2O)^n.$$

`mem_oddLattice_iff`: $v\in L$ if and only if $v_i\in O$ for $i\le n$ and
$v_i/2\in O$ for $i>n$.

The pairing is $B(x,y)=x\cdot(Qy)$ with $Q$ = `gram .oddSO n F`, the
antidiagonal matrix of ones. So $B(x,y)=\sum_i x_i\,y_{2n-i}$
(`oddPairing_eq`), and $B$ is symmetric (`oddPairing_comm`).
`sum_eq_mid_add_two_mul` splits a sum $\sum_i f(i)$ of a reversal-invariant
$f$ as $f(n)+2\sum_{i<n}f(i)$. `mem_integer_of_sq_mem`: an element of $F$
whose square lies in $O$ lies in $O$.

The facts below use $2$ in an essential way. When the residue
characteristic is $2$, the element $2$ is not a unit of $O$. Let $v$ be
isotropic, $B(v,v)=0$, with $v_i\in O$ for $i<n$ and $v_i/2\in O$ for $i>n$.
Then

$$v_n^2=-2\sum_{i<n}v_i\,v_{2n-i},$$

so

$$(v_n/2)^2=-\sum_{i<n}v_i\,(v_{2n-i}/2)\in O,$$

hence $v_n/2\in O$.

- `half_mid_mem_of_isotropic`: under these hypotheses, $v_n/2\in O$.
- `mem_oddLattice_of_isotropic`: under these hypotheses, $v\in L$.
- `half_pairing_mem`: if $x,v\in L$ and $v_n/2\in O$, then $B(x,v)/2\in O$.
  In $\sum_i x_iv_{2n-i}/2$, the terms with $i<n$ are $x_i\cdot(v_{2n-i}/2)$,
  the middle term is $x_n\cdot(v_n/2)$, and the terms with $i>n$ are
  $(x_i/2)\cdot v_{2n-i}$.
- `half_pairing_mem_of_isotropic`: if $x,v\in L$ and $v$ is isotropic, then
  $B(x,v)/2\in O$.
- `chord_ratio_mem`: let $v,w\in L$ be isotropic with $B(v,w)/2$ a unit
  (valuation $1$), and let $x\in L$. Then
  $B(x,v-w)\,B(v,v-w)^{-1}\in O$. Since $B(v,v)=0$,

  $$\frac{B(x,v-w)}{B(v,v-w)}=\frac{B(x,v)/2-B(x,w)/2}{-B(v,w)/2},$$

  a difference of integral elements divided by a unit.

For $u=v-w$ with $v$, $w$ isotropic, $B(u,u)=-2B(v,w)=2B(v,u)$. So the
reflection in $u$ is $x\mapsto x-\frac{B(x,u)}{B(v,u)}\,u$, and it carries $v$
to $w$. Together with $u\in L$, `chord_ratio_mem` shows that this reflection
maps $L$ into $L$. This module states only the integrality of the ratio; it
does not define the reflection.

## Source

The antidiagonal realization of $\mathrm{Sp}_{2n}$ and $\mathrm{SO}_{2n+1}$
follows Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3:
§1.2 and §A.3. The lattice computations are elementary and are the ones
carried out in the Lean proofs above.
