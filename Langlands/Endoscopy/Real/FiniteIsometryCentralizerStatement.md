# Finite centralizers of bilinear isometries

Let $V$ be finite-dimensional over a field of characteristic zero and let
$B$ be an `EpsilonHermitianForm` for the trivial field involution. This
allows a symmetric or alternating bilinear form. Take any set $S$ of
isometries and suppose its centralizer $C$ in the full isometry group is
finite. `FiniteIsometryCentralizerStatement` asserts three consequences.

* An endomorphism $X$ commuting with $S$ and satisfying
  $B(Xv,w)+B(v,Xw)=0$ for all $v,w$ is zero.
* Each $g\in C$ satisfies $g^2=1$.
* $C$ is abelian.

This is an elementary alternative for the finite centralizers in AGIKMS
(arXiv:2410.13504v3), Appendix E.1, pp. 196–197. For all but finitely many
scalars $t$, both $tI-X$ and $tI+X$ are invertible. Pulling back $B$ by
either gives the same form, since the two mixed terms cancel. Hence
$$
 c_t=(tI+X)(tI-X)^{-1}
$$
belongs to $C$. Finiteness forces $c_t=c_u=c$ for two distinct scalars.
Subtract the relations $c(tI-X)=tI+X$ and $c(uI-X)=uI+X$ to obtain $c=I$,
then $2X=0$. Taking $X=g-g^{-1}$ proves the second assertion. Inversion
now fixes both $g h$ and each factor, so $g h=h g$.

This argument uses only the bilinear isometry relation, including for
degenerate forms. The finiteness hypothesis concerns the centralizer itself.
Finiteness of its component group alone would be insufficient for this
argument.
