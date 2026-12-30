# Replacing Cartan parameters in a diagonal action

`CartanTruncation.replacement` supplies the geometric condition of
`CartanCountingStatement` for an action with diagonal weight coordinates.
The argument below is an elementary way to keep the compact set in the
conclusion independent of the level.

Write $A(y)$ for the lattice family and $e$ for the coordinate map, with

$$
e(A(y)^{-1}v)_i=\pi^{-w_i(y)}e(v)_i,\qquad 0<|\pi|<1.
$$

Here group actions on vectors are written by juxtaposition. Suppose $U$ is
compact in the open set $V$. Assume that for every compact $B'$ the elements
$h$ with $h^{-1}V\cap B'\ne\varnothing$ belong to $CTC$ for some compact
$C$ depending on $B'$. The outer factors in the decomposition
$g=uA(y)v$ lie in a fixed compact set $R$.

Choose $\delta>0$ such that for $x\in U$ and $u\in R$ we have
$x+u e^{-1}(d)\in V$ whenever $\|d\|_\infty<\delta$. This follows by
continuity and compactness of $R\times U$. Take $M>0$ bounding the coordinate
norm on $R^{-1}U\cup RB$ for the given compact target $B$. For nonzero $a$,
choose $b\in\mathbb N$ with

$$
|\pi|^b<\min\{|a|,\delta/(2M)\}.
$$

If $x\in U$ and $a^n g^{-1}x\in B$, put $r=e(u^{-1}x)$. The commutation
of the action with scalars gives
$|a|^n |\pi|^{-w_i(y)}|r_i|\le M$ by applying $v$ to the target vector.
For $w_i(y)>b(n+1)$ this gives

$$
|r_i|\le M|a|^{-n}|\pi|^{w_i(y)}\le M|\pi|^b\le \delta/2.
$$

Set these coordinates to zero and keep all other coordinates, obtaining $r'$.
Then $u e^{-1}(r')=x+u e^{-1}(r'-r)\in V$. For any $z$ with $w_i(z)\le 0$
on the retained indices, the coordinates of $A(z)^{-1}e^{-1}(r')$ have norm
at most $M$. Hence $uA(z)\in CTC$ by the hypothesis applied to the image
under $e^{-1}$ of the closed ball of radius $M$. This ball is compact by
properness of the field and finiteness of the index set. Taking
$W=R^{-1}C\cup C$ gives $A(z)\in WTW$ as required.
