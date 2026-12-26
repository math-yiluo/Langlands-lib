# Proof of the restriction identities

`Langlands.Endoscopy.CoTempered.mixedProjection` proves
[`MixedProjectionStatement`](MixedProjection.md), the support calculation that
restricts the induction operators of AGIKMS §7.6 to one family of a packet
table. Write $P$ for `MixedProjection.project (keep G)`, the coordinate
projection retaining the labels whose group fiber satisfies `Within G`, that
is, lies in the family of $G$ and has the parity of its standard degree. Write
$[x]$ for `atom x`, so that `cut` replaces an induction $I$ by $IP$.

## The occurrence test

The label `TableOcc.code` of an occurrence $\tau$ lies in the fiber of the
group `(B.P τ.key).group`, and `PacketTable.group_eq` identifies the index of
this group with `τ.key.G`. So `keep G τ.code` is `Within G τ.key.G` after one
rewrite.

## The Jacquet operators preserve the family

Fix $F$ = `T.jac b d`. If the coefficient of $y$ in $F[x]$ is nonzero, then
`TableJacquetData.Actual` identifies it with a multiplicity in
`TableJacquetData.Count`. That definition makes the coefficient zero when no
Levi joins the two group fibers, so a Levi exists. The hypothesis on Levis
gives `Within` from the index of the fiber of $x$ to that of $y$. If
`Within H J` holds, then `Within G H ↔ Within G J`: the families agree by cases
on the three indices, and the parities agree because those of $H$ and $J$ do.
Hence `keep G x ↔ keep G y` whenever $F[x]$ has $y$ in its support.

On a singleton this gives $F P[x]=P F[x]$. If $x$ is retained, then
$P[x]=[x]$ and every constituent of $F[x]$ is retained, so $P$ fixes $F[x]$. If
$x$ is discarded, then $P[x]=0$ and every constituent of $F[x]$ is discarded,
so $PF[x]=0$. Writing an element as a finite sum of multiples of singletons,
linearity gives $FP=PF$.

## The laws other than the endpoint

`Laws.inside` and `Laws.support` hold because $P[x]=[x]$ for a retained label
and $P[x]=0$ for a discarded one. If $I$ commutes with $F$, then
$F(IP)=IFP=I PF$, which is `Laws.commutes`. Each of the four identities of
`ECR.PairDerivative` for the operators $A,L,R,D$, evaluated at $Pz$ and
combined with $FP=PF$, is the corresponding identity for $AP,LP,RP,DP$
evaluated at $z$. This is `Laws.pair`.

## The endpoint

Let a `MixedEndpoint.Row` be given with base $\sigma$, quotient $q$ and
selected constituent $v$. By hypothesis $\sigma$ is retained and $P$ fixes
$A[\sigma]$. Since $v$ occurs in $A[\sigma]$ (`Row.inRow`), $v$ is retained.
With `Row.previous`, $[q]=F[v]=FP[v]=PF[v]=P[q]$. Since $P$ commutes with $F$
and fixes $A[\sigma]$, it fixes $F(A[\sigma])$. By `PairDerivative.full` this
element is $A(F[\sigma])+L[\sigma]+R[\sigma]$, whose coefficients are sums of
natural numbers, so the support of $L[\sigma]$ is retained and $P$ fixes
$L[\sigma]$. By `Row.residual`, $L[\sigma]=[q]+C_0$. Applying $P$ and
cancelling $[q]$ gives $PC_0=C_0$.

These identities give the fields of the cut row. The pair identities come
from the previous section. On $[\sigma]$ the cut operators $AP$ and $LP$
agree with $A$ and $L$, so `Row.inRow` is unchanged. The
exchange `Row.commute` becomes $L(PA[\sigma])=A(PL[\sigma])$, which is the
original exchange because $P$ fixes both arguments. The residual
decomposition is unchanged and $AP C_0=AC_0$ is tempered. The inner support
uses $DP[q]=D[q]$, and `Row.others` uses $LP[v]=L[v]$. For uniqueness, every
$w$ in the support of $A[\sigma]$ is retained, so $LP[w]=L[w]$ and the
original uniqueness applies. The fields `reduced`, `previous`, `head` and
`positive` do not involve the inductions and are kept.
