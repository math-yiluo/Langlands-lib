# Iwasawa decomposition for p-adic split Sp and odd SO

This module proves `SplitBC.IwasawaStatement` of
[`ClassicalIwasawaStatement`](ClassicalIwasawaStatement.md) as
`SplitBC.iwasawaStatement`: for every p-adic field $F$, both families
(`Family.sp`, $G=\mathrm{Sp}_{2n}$, and `Family.oddSO`, $G=\mathrm{SO}_{2n+1}$),
every rank $n$ and every set of cuts $c$, the subgroup `integralModel F b n` is a
`CompactModel` for the standard parabolic `standardParabolic F c` and the Jacquet
cell `jacquetCell F c`.

Three of the four fields are already in the Library, in
[`SplitBCOpenCellProof`](SplitBCOpenCellProof.md): `isCompact_integralModel`,
`isOpen_integralModel` and `long_mem_integralModel`. This module proves the
remaining field `iwasawa`, the factorization $g=pk$ with $p\in P$ and
$k\in K$ = `integralModel F b n`.

## Setting

Write $N$ = `size b n` ($2n$ or $2n+1$), $\mathcal O$ for the valuation ring and
$J$ = `gram b n F` for the antidiagonal Gram matrix, with entry
$\pm1$ at $(x,\bar x)$, where $\bar x$ = `x.rev` $=N-1-x$. The form
$B(x,y)=x^{\mathsf T}Jy$ is `form b n F`, the column $\varepsilon$-Hermitian form
`UnitaryGroup.epsilonFormOf` of $J$ for the identity involution and the sign
`formSign b` ($-1$ for $\mathrm{Sp}$, $1$ for $\mathrm{SO}$; `gram_swap`). In
coordinates $B(x,y)=\sum_a x_a\,s_a\,y_{\bar a}$ with $s_a$ = `gramSign b n F a`
(`form_eq_sum`).

Let $\kappa$ = `pinScale b F` ($1$ for $\mathrm{Sp}$, $2$ for $\mathrm{SO}$) and
let $\sigma_a$ = `scale b n F a` be $\kappa$ for $a>n$ and $1$ otherwise, the
diagonal entries of `latticeScale b F`. The lattice
$L$ = `modelLattice b n F` = `scaledLattice 𝒪 (latticeScale b F)` consists of the
vectors with $\sigma_a^{-1}v_a\in\mathcal O$ for all $a$
(`mem_modelLattice_iff`); it is $\mathcal O^{2n}$ for $\mathrm{Sp}$ and
$\mathcal O^n\oplus\mathcal O\oplus(2\mathcal O)^n$ for $\mathrm{SO}$. By
`mem_integralModel_iff` (module `SplitBCOddLattice`), $K$ is the stabilizer of $L$
in $G$.

## Reduction to a single isotropic vector

`coordinates b n K` records $G$ with the inclusion into
$\mathrm{GL}_N$, the form $B$ and the $n$ outer hyperbolic pairs
$(a,\bar a)$, $a<n$, as `IsotropicFlagCoordinates` (module
`IsotropicFlagReduction`). The field `axis` is `form_single_left`; `invariant`
is `UnitaryGroup.mem_ofForm_iff_epsilonFormOf`. By
`IsotropicFlagCoordinates.ReducesLines.factor_of_entries`, the factorization follows
from two facts:

* `reducesLines`: for each $i<n$ and each nonzero isotropic $z$ with
  $z_j=z_{\bar j}=0$ for $j<i$ there is $k\in K$ that fixes each $e_j$, $j<i$
  (so $k$ lies in `initialFlag`), and sends $z$ into the line of $e_i$.
* `mem_standardParabolic_of_entries`: an element of $G$ whose entries $(x,y)$
  with $y<x$ vanish whenever $y<n$ or $\bar x<n$ lies in $P$. By
  `SelfDualBlocks.mem_parabolic_iff` it suffices that $g_{xy}=0$ when
  `cutLabel b c y < cutLabel b c x`; monotonicity of the label gives $y<x$, a
  negative label at $y$ gives $y<n$ (`lt_of_cutLabel_neg`), and otherwise the
  label at $x$ is positive and $\bar x<n$ (`rev_lt_last_of_cutLabel_pos`, `last_le`).

## Chords

For isotropic $u,t$ with $B(u,u-t)\neq0$, the module `Chord` gives the isometry
$x\mapsto x-\frac{B(x,u-t)}{B(u,u-t)}(u-t)$ of the form, which sends $u$ to $t$
and fixes every $x$ with $B(x,u-t)=0$ (`EpsilonHermitianForm.chordMatrix`).
`Carries b n F i u t` says that an element of `UnitaryGroup.ofForm` stabilizes
$L$, fixes $e_j$ for $j<i$ and sends $u$ to $t$; it is transitive
(`Carries.trans`) and compatible with scalars (`Carries.smul`).

`carries_of_chord`: if $u,t\in L$ are isotropic, vanish at the coordinates
$\bar j$, $j<i$, and $\kappa^{-1}B(u,t)$ is a unit, the chord gives
`Carries b n F i u t`. Since $B(u,u-t)=-B(u,t)$, the ratio of pairings is
$-\kappa^{-1}(B(x,u)-B(x,t))\,(\kappa^{-1}B(u,t))^{-1}$, which is integral for
$x\in L$ by `half_form_mem`: $\kappa^{-1}B(x,y)\in\mathcal O$ for $x,y\in L$ with
$y$ isotropic (trivial for $\mathrm{Sp}$; for $\mathrm{SO}$ this is
`half_pairing_mem_of_isotropic`, where isotropy forces the middle coordinate of $y$
into $2\mathcal O$). The same holds with $u,t$ exchanged, so
`chord_mem_iff` shows that the chord stabilizes $L$. The vector $e_j$ is fixed
because $B(e_j,u-t)=\pm(u-t)_{\bar j}=0$.

## The single-vector step

`exists_carries` proves `Carries b n F i z (μ • e_i)` for some scalar $\mu$.
By `exists_ne_rev`, $z_a\ne0$ for some $a\ne\bar a$ (for $\mathrm{SO}$, a nonzero
isotropic vector is not a multiple of the middle vector). Choose $f$ with
$f\ne\bar f$ and $z_f\ne0$ maximizing the valuation of $\sigma_a^{-1}z_a$ among such
$a$, put $\mu=\sigma_f^{-1}z_f$ and $v=\mu^{-1}z$. Then $v_f=\sigma_f$ and
$\sigma_a^{-1}v_a\in\mathcal O$ for $a\ne\bar a$, and
`mem_modelLattice_of_isotropic` (for $\mathrm{SO}$,
`mem_oddLattice_of_isotropic`) gives $v\in L$.

With $\hat e_a=\sigma_a e_a$ (`basisVec`), one has
$\sigma_a\sigma_{\bar a}=\kappa$ for $a\ne\bar a$ (`scale_mul_rev`), so
$\kappa^{-1}B(\hat e_a,\hat e_{\bar a})=\pm1$ (`valuation_pair`), and also
$\kappa^{-1}B(v,\hat e_{\bar f})=\pm1$. Chords then carry
$v\mapsto\hat e_{\bar f}$, and
* if $f=\bar i$, this is $\hat e_i=e_i$;
* if $f=i$, a further chord carries $\hat e_{\bar i}\mapsto\hat e_i$
  (`carries_basisVec_rev`);
* otherwise two further chords carry
  $\hat e_{\bar f}\mapsto y\mapsto\hat e_i$ with $y=\hat e_f+\hat e_{\bar i}$,
  which is isotropic since $f\notin\{i,\bar i\}$, with
  $\kappa^{-1}B(\hat e_{\bar f},y)=\pm1$ and $\kappa^{-1}B(y,\hat e_i)=\pm1$.

All vectors involved vanish at the coordinates $j$ and $\bar j$ for $j<i$, since
$z$ does and $i,\bar i,f,\bar f$ differ from them. Scaling by $\mu$ gives the
claim.

## The determinant

For $\mathrm{Sp}$, `points` imposes no determinant condition. For $\mathrm{SO}$,
an element of `UnitaryGroup.ofForm` has determinant $\pm1$
(`det_eq_one_or_of_mem_ofForm`); if it is $-1$, `exists_mem_points` multiplies by
`midSign`, the diagonal matrix with $-1$ at the middle coordinate $n$ and $1$
elsewhere. It preserves $B$ (`midSign_mem_ofForm`) and $L$
(`midSign_mulVec_mem_iff`), has determinant $-1$ (`det_midSign`), and fixes every
vector vanishing at the middle coordinate, in particular $e_j$ for $j<n$ and
$\mu e_i$ (`midSign_mulVec_of`). The resulting element lies in `points b n F`
and, by `mem_integralModel_iff`, in `integralModel F b n`; this proves
`reducesLines`.

## Source

The statement follows the matrix realization of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §1.2 and Appendix A.3; see the statement
page. The proof above is the standard lattice argument for the Iwasawa
decomposition with respect to a hyperspecial maximal compact subgroup, written
with chords (reflections or transvections along $u-t$) in place of a Witt basis
of the lattice.
