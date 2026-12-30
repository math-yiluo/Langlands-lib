# Simultaneous reduction of positive weights

The lemmas in `CartanTruncation` adapt the finite weight argument of
`CartanWeightCut` to control the cost of changing a Cartan parameter. They
apply to a finite family of additive maps $w_i:L\to\mathbb Z$ on an abelian
group. The cost used for the orbit estimate is the height of the associated
group element.

## A finite choice of shifts

For $x\in L$ consider the vector $b(x)_i=\max(0,1-w_i(x))$ in the finite
product of copies of $\mathbb N$. By Dickson's lemma its image has only
finitely many minimal elements, and for each $x$ some minimal element lies
below $b(x)$. Choose one preimage for each minimal element. `shift_one`
uses the maximum of zero and a common upper bound $C$ for the costs of
these representatives. If $z$ represents a minimal element below $b(x)$,
then $w_i(z)\ge\min(1,w_i(x))$ for every $i$. Thus

$$w_i(x-z)\le\max(0,w_i(x)-1).$$

With subadditive cost vanishing at zero, `shift_many` adds the successive
shifts, starting at zero. Induction gives a single $z$ of cost at most $CN$
with $w_i(x-z)\le\max(0,w_i(x)-N)$ simultaneously for every $i$.

## Returning to a compact set

In `compact_return` write $g=u A(\lambda)v$ with $u,v$ in a fixed compact
set $K$. In continuous linear coordinates $e$, the action of
$A(\lambda)^{-1}$ is diagonal with entries $\pi^{-w_i(\lambda)}$, where
$0<|\pi|<1$. Suppose $x\in U$ and $a\cdot(g^{-1}\cdot x)\in B$ for fixed
compact sets $U,B$, with $a\ne0$ and $-\log|a|\le R$, $R\ge1$. The group
action commutes with scalar multiplication. The images of $K^{-1}U$ and
$KB$ under $e$ are compact, so some $M>0$ bounds all their coordinates.
Writing $r=e(u^{-1}\cdot x)_i$ and $k=w_i(\lambda)$ gives

$$|r|\le M,\qquad |a\pi^{-k}r|\le M.$$

Set $d=-\log|\pi|$ and $N=\lceil R/d\rceil$. Then $|\pi|^N\le |a|$ and
$N\le(d^{-1}+1)R$. Apply `shift_many` with cost $H(A(z))$ for the given
continuous subadditive height $H$ vanishing at the identity. Let
$p=uA(\lambda-z)$ and $k'=w_i(\lambda-z)$. In `shifted_coordinate`, if
$k'\le0$, the first bound gives $|\pi^{-k'}r|\le M$. Otherwise
$k'\le k-N$, so $|\pi|^{-k'}\le |a||\pi|^{-k}$ and the second bound
suffices. Thus $p^{-1}\cdot x$ belongs to the image under $e^{-1}$ of a
fixed closed ball, compact by properness of the field and finiteness of
the coordinate set.

Finally $p^{-1}g=A(z)v$. If $P$ bounds $H$ on $K$, subadditivity yields
$H(p^{-1}g)\le (C(d^{-1}+1)+\max(0,P))R$. Both the compact set and this
coefficient are independent of $x,g,a,R$.
