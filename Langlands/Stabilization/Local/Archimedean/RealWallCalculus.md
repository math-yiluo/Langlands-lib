# Finite expansions at a real wall

`RealWallCalculusStatement` isolates the analytic steps common to the stable
and endoscopic arguments in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, IX.4.2 (7)–(10), (20)–(25), pp. 1031–1034 and
1041–1043, and IX.4.5 (9)–(11), (20) and the conclusion on pp. 1061–1062.
It uses `JumpPair` for the two traces of one symbol on each Cartan.

* When changing symbols preserves the required reflection parities and the
  new split trace is $m$ times the old one off zero, put the whole factor
  $mk$ into the compact trace. The resulting coefficient is one.
* Suppose each member $i$ of a nonempty finite fibre gives the same split
  trace $f$ and a compact trace $g_i$ with coefficient $|I|k$. The jump for
  $f$ then has compact term $k\sum_i g_i$. In IX.4.2 the fibre has size
  $2^{c(\eta[y])}$.
* `WallExpansion` gives $F=\phi+\sum_y A_y-\sum_s B_s$ on an open set
  containing the punctured split ray near zero. All terms on the right are
  smooth there and $\phi$ is also smooth on a neighbourhood of the centre.
  Fix a symbol $U$. Suppose the differentiated terms have jumps with
  normalized compact traces $a_y,b_s$. If $g$ has both one-sided limits
  and, for odd $U$, the difference $\sum_y a_y-\sum_s b_s-kg$ tends to
  zero on both sides, the derivative of $F$ satisfies `JumpPair` with
  compact trace $g$ and coefficient $k$.

The last clause accommodates an exact compact identity on a deleted
neighbourhood as well as a comparison of boundary values. The geometry of
the two Cartans and the transfer identities enter separately in applications.
