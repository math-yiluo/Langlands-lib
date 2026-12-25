# Proof of the descent index identity

`descentIndexLaws` proves `DescentIndexLaws`, the count of lifts in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.14(4)–(6), pp. 236–237, in the common torus coordinates of
`DescentCenters`. Recall that `H.relIndex K` is the index $[K:H\cap K]$,
with value $0$ for an infinite index. With the inclusions of
`DescentCenters` ($G\le M$, $G\le L$, $G\le G'$, $L\le L'$, $G'\le L'$, and
$MG'=M'$, $ML=R$, $RL'=R'$, so also $M\le M'$, $M,L\le R$, $G'\le M'$ and
$R\le R'$) the quantities of the statement are

- $k=|\ker p_2|$ for the projection $p_2$ (`DescentCenters.projection`),
- $m=[M':M]$, $g=[G':G]$, $l=[L':L]$, $r=[R':R]$, the four center indices,
- $e_0=[M'\cap L':G']$.

## Surjectivity and the kernel

`DescentCenters.projection` is `centerQuotientMap M R G L`. Since $M\le R$,
$M\cap R=M$, and the hypothesis $(M\cap R)L=R$ of
`centerQuotientMap_surjective` is $ML=R$; this gives
`DescentCenters.projection_surjective`. The lemma
`centerQuotientMap_kernel` gives $k=[(M\cap R)\cap L:G\cap L]$, which is
$[M\cap L:G]$ because $M\le R$ and $G\le L$
(`DescentCenters.projection_card`).

## The integral identity

`DescentCenters.cross_product` proves $kml=rge_0$ from four index
computations. Each is an identity of natural numbers obtained from
`Subgroup.relIndex_inf_mul_relIndex`, `Subgroup.relIndex_mul_relIndex` and
`Subgroup.relIndex_sup_left`, which hold without any finiteness assumption,
so the identity also holds when some index is infinite.

1. Put $J=[M\cap L':G]$. The private lemma `index_tower` applies the
   modular law $(ML)\cap L'=L(M\cap L')$, valid since $L\le L'$, so that
   $[(ML)\cap L':L]=[M\cap L':M\cap L]$, and then the tower
   $G\le M\cap L\le M\cap L'$. With $ML=R$ this is
   $$k\,[R\cap L':L]=J.$$
2. Since $G'\le M'\cap L'$ and $MG'=M'$, one has $M(M'\cap L')=M'$. The
   tower $G\le M\cap L'\le M'\cap L'$, where $M\cap(M'\cap L')=M\cap L'$,
   then gives $$J\,m=[M'\cap L':G].$$
3. The tower through $R\cap L'$, with $[L':R\cap L']=[RL':R]=[R':R]$, gives
   $$[R\cap L':L]\,r=l.$$
4. The tower $G\le G'\le M'\cap L'$ gives $$g\,e_0=[M'\cap L':G].$$

Hence $kml=r\,(k[R\cap L':L])\,m=rJm=r\,[M'\cap L':G]=rge_0$; the last
rearrangement is `ac_rfl`.

## The two complex identities

Assume $k,m,l\ne0$. The private lemma `divide_cross` deduces from
$kml=rge_0\ne0$ that $g\ne0$ and $e_0\ne0$, and then, clearing denominators
over $\mathbb C$, that $k\,\bigl((m/g)/e_0\bigr)=r/l$. Since
`endoscopicFactor True m g` is $m/g$ and `DescentCenters.weight` is
$(m/g)/e_0$, this is the first identity $kX=r/l$, equation (6).

For the second identity, let $G\le M\le R$ and $G\le L\le R$ be any
subspaces of a finite-dimensional real inner product space, and write $d$
for `descentD G R M L`. The last conjunct of `descentGeometryLaws` (module
`DescentGeometryProof`), applied to the subgroups $G',M',L'$ of the torus,
gives `descentE G R M L G' M' L'` $=d/e_0$, whether or not the direct sum
test `DescentComplementary` holds. Substituting this and the first identity,
$$k\cdot\frac{m}{g}\cdot\frac{d}{e_0}=d\cdot k\,\frac{m/g}{e_0}=d\cdot\frac rl,$$
which is the identity
$k\,i_{M'}(G,G')\,e^{G'}_{R'}(M',L')=d^G_R(M,L)\,i_{R'}(L,L')$ of the
statement.
