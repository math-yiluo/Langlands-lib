# Iwasawa decomposition for the standard p-adic unitary Jacquet cells

`Langlands.Endoscopy.QuasiSplitUnitary.unitaryIwasawa` proves
[`UnitaryIwasawaStatement.{u, v}`](UnitaryIwasawaStatement.md). Fix a prime
$p$, fields `F : PadicField.{u} p` and `E : PadicField.{v} p` with a quadratic
$F$-algebra structure on $E$ compatible with the $\mathbf Q_p$-algebras, and
let `b`, `n` and `c : EvenOrthogonal.Cuts n` be arbitrary. The proof covers
both families, every rank, every standard cut flag and every quadratic
extension, ramified and dyadic ones included. It takes for $K$ the
stabilizer of the standard lattice, [`integralModel F E b n`](UnitaryJacquetCell.md):
the unitary matrices $g$ such that $g$ and $g^{-1}$ have entries in the
valuation ring $\mathcal O_E$. The same $K$ serves for every cut flag.
`UnitaryJacquetCell` proves that it is compact and open and contains the
long representative (`isCompact_integralModel`, `isOpen_integralModel`,
`long_mem_integralModel`). This file proves the remaining property: every
$g\in G$ factors as $g=ak$ with $a$ in the standard parabolic $P$ and $k\in K$.

## The form

Write $d$ for `size b n` (equal to $2n$ or $2n+1$), $\bar{\ }$ for
`conjugation F E` and $r(k)=d-1-k$ for `Fin.rev`. The group `points F E b n`
is the unitary group of the signed antidiagonal
`Shimura.KottwitzDual.signedAntidiagonal`, $J_{k,r(k)}=(-1)^k$. The module
works with the column form

$$B(x,y)=x\cdot J\bar y=\sum_k x_k(-1)^k\,\overline{y_{r(k)}}$$

(`signedForm`, built with `UnitaryGroup.epsilonFormOf`). Because
$(-1)^{k}=(-1)^{d-1}(-1)^{r(k)}$, the matrix satisfies
$J_{ji}=\varepsilon\,\overline{J_{ij}}$ with $\varepsilon=(-1)^{d-1}$
(`formSign`), so $B$ is $\varepsilon$-Hermitian. Thus $B$ is Hermitian in
odd size and skew-Hermitian in even size, and one argument covers both
parities. `mem_groupOf_iff_signedForm` identifies the unitary group with the
isometry group of $B$. On coordinate vectors,
$B(e_a,x)=(-1)^a\,\overline{x_{r(a)}}$ and
$B(x,e_a)=x_{r(a)}(-1)^{r(a)}$, so $e_a$ is isotropic exactly when
$r(a)\ne a$, that is, unless $a$ is the middle index of odd size.

## Reduction to one vector

`flagCoordinates` records $G$, its inclusion in $\mathrm{GL}_d(E)$ and $B$
as `IsotropicFlagCoordinates` with $r=n$. The axis condition holds because
$B(e_i,x)=0$ exactly when $x_{r(i)}=0$. The theorem
`IsotropicFlagCoordinates.ReducesLines.factor_of_entries` of
[`IsotropicFlagReduction`](IsotropicFlagReduction.md) then reduces the
factorization to two facts.

1. *Parabolic membership* (`mem_standardParabolic_of_entries`). Suppose
   $g_{ij}=0$ whenever $j<i$ and either $j<n$ or $r(i)<n$. Then $g\in P$.
   Indeed, the middle block $[n,d-n)$ has at most one index, so every entry
   strictly below the diagonal has its column among the first $n$ or its
   row among the last $n$. Since cut labels are monotone, every entry that
   `SelfDualBlocks.mem_parabolic_iff` requires to vanish lies strictly
   below the diagonal.
2. *Line reduction* (`reducesLines`, the property `ReducesLines` of
   $K$). Let $i<n$ and let $z\ne0$ be isotropic with $z_j=z_{r(j)}=0$ for
   all $j<i$. Then some $k\in K$ in `initialFlag` of level $i$ satisfies
   $(kz)_j=0$ for all $j>i$. Membership in `initialFlag` of level $i$
   means that each column $j<i$ of $k$ vanishes below the diagonal.

## Line reduction

Let $|\cdot|$ be the valuation of $E$. The automorphism $\bar{\ }$
preserves $\mathcal O_E$ (`valuation_conjugation_le_one`, from
`Ramification.Padic.integerAutomorphism`). The one-vector step
`exists_integral_reduction` is stated for any field with an involutive
automorphism and a valuation whose ring the automorphism preserves. It is
applied to $E/F$ with $i<n\le d-n$, so $i<r(i)$.

**Pivot** (`exists_pivot`). A nonzero isotropic $z$ attains its largest
absolute value at a coordinate $j_0$ with $r(j_0)\ne j_0$. Take $j_0$ of
largest $|z_{j_0}|$ among the indices with $r(j)\ne j$. In even size this
covers all indices. In odd size, suppose the middle index $m$ had
$|z_m|>|z_{j_0}|$. Then $u=z_m^{-1}z$ is integral, $u_m=1$ and $|u_k|<1$ for
$k\ne m$. The middle term of $B(u,u)$ is $(-1)^m$. Every other term
$u_k(-1)^k\overline{u_{r(k)}}$ has absolute value less than $1$. By the
ultrametric inequality $|B(u,u)|=1$, contradicting isotropy. Since
$z\ne0$, we get $z_{j_0}\ne0$. The vanishing of $z$ at $j$ and $r(j)$
for $j<i$ forces $j_0\ge i$ and $r(j_0)\ge i$.

**Normalization.** The vector $u=z_{j_0}^{-1}z$ is integral and
isotropic, $u_{j_0}=1$, and $u_{r(j)}=0$ for $j<i$.

**Chords.** For an $\varepsilon$-Hermitian form, `EpsilonHermitianForm.chordMatrix`
from [`Chord`](../../LinearAlgebra/EpsilonHermitian/Chord.md) is the
isometry $T(x)=x-B(x,v-w)\,B(v,v-w)^{-1}(v-w)$. It carries $v$ to $w$
whenever $B(v,v)=B(w,w)$ and $B(v,v-w)\ne0$, and its inverse is the chord
of the reversed pair. `integrallyCarries_of_pairing` proves the following.
Let $x,y$ be integral and isotropic with $B(x,y)=\pm1$ and
$x_{r(j)}=y_{r(j)}=0$ for $j<i$. Then the chord from $x$ to $y$ lies in
$K\cap$ `initialFlag` of level $i$. Here $B(x,x-y)=-B(x,y)=\mp1$ and
$B(y,y-x)=-\varepsilon\,\overline{B(x,y)}=\pm1$. Both inverses are therefore
$\pm1$. The matrix entries are
$\delta_{lj}-(v-w)_l(-1)^j\,\overline{(v-w)_{r(j)}}\,B(v,v-w)^{-1}$, so they
are integral for both the chord and its inverse
(`chordMatrix_entry_mem`). For $j<i$ the difference vanishes at $r(j)$.
Hence $B(e_j,x-y)=0$, the chord fixes $e_j$, and its column $j$ is $e_j$.
No factor of $2$ and no uniformizer enters, so the residue characteristic
and the ramification of $E/F$ play no role.

**Carrying $u$ to $e_i$.** The relation `IntegrallyCarries`, "carried by
an element of $G\cap K\cap{}$`initialFlag` of level $i$", is reflexive
and transitive. It links three steps.

* From $u$ to $e_{r(j_0)}$: one chord, since
  $B(u,e_{r(j_0)})=u_{j_0}(-1)^{j_0}=\pm1$ and $e_{r(j_0)}$ is isotropic.
* From $e_c$ to $e_t$ with $c=r(j_0)$ and $t=i$
  (`integrallyCarries_single`). Here $r(c)\ne c$, $r(t)\ne t$, and
  $c,r(c),t,r(t)\ge i$. If $t=c$, take the identity. If $t=r(c)$, use one
  chord, since $B(e_c,e_{r(c)})=(-1)^c$. Otherwise use two chords through
  $y=e_{r(c)}+e_{r(t)}$, which is integral and vanishes at $r(j)$ for
  $j<i$. Since $B(e_a,e_b)\ne0$ only for $b=r(a)$, the four terms of
  $B(y,y)$ vanish because $c\ne r(c)$, $t\ne r(t)$ and $t\ne r(c)$; so $y$
  is isotropic. Its pairings are $B(e_c,y)=(-1)^c$ and
  $B(y,e_t)=(-1)^{r(t)}$.
* The composite $k$ satisfies $kz=z_{j_0}e_i$, so $(kz)_j=0$ for $j>i$.

In total at most three chords are used. No lattice other than the
standard one is needed, because every pairing used is $\pm1$.

## Sources

The group, the form, the parabolic and the Jacquet representative are those of
[`UnitaryIwasawaStatement`](UnitaryIwasawaStatement.md). They follow Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§§1.1–1.2 pp. 16–17 and Appendix A.3 p. 142, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The factorization $G=PK$ is the Iwasawa decomposition for the stabilizer
of a self-dual lattice. The proof here does not follow a published route. It
is the elementary column reduction above, which uses no Bruhat–Tits theory
and no input beyond the cited Library results.
