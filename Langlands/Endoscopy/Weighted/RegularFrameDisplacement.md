# Displacement of a regular frame by a Higgs automorphism

Let $P$ be a Higgs object on the curve family $F=X\times_B S$, with
parameter $a$, frame torsor $Q$ under $A=G_F$, and centralizer $H=J_a$.
Write $E_r$ for stabilizer evaluation in a frame $r$. Suppose evaluation
identifies the centralizer with the stabilizer for fields in an open $U$.
Let $v$ be an automorphism of the underlying Higgs pair. The following
construction relates $v$ to the point of $H$ used to test rigidity at a
mark.

For $r$ over a test $W\to F$ with field in $U$, `frameDisplacement` is
the unique $j\in H(W)$ with
$$
 E_r(j)\cdot r=v(r).
$$
Indeed the lifted fields of the two frames agree, as can be checked after
the monomorphism from the scheme fibre. The unique translating element
from `existsUnique_translate` acts by inverse evaluation. Taking its
inverse gives existence and uniqueness in the displayed convention.

For any further test $p:Z\to W$ and **any** frame $s$ over $Z$,
`frameDisplacement_apply` gives $E_s(p^*j)\cdot s=v(s)$. By simple
transitivity write $s=g\cdot p^*r$. Evaluation pulls back naturally and
changes by conjugation under $g$, and $v$ is equivariant. This proves
the formula. Thus for a family $W$ of frames over some $R\to F$, two
maps into $W$ over $R$ pull $j$ back to the same point. Both points give
the prescribed displacement on the first pulled-back frame, which is
regular, so uniqueness applies (`frameDisplacement_invariant`). If the
pulled-back frame is fixed by $v$, uniqueness also gives $p^*j=1$.

On $Q$ itself, `bundleGauge` is the morphism $Q\to A$ over $F$ taking a
frame to the unique acting group element sending it to its image under
$v$. This follows by simple transitivity on the identity frame and
pullback and requires no regularity. By the formula on further tests,
its value on $s$ is $E_s(p^*j)$ (`bundleGauge_evaluate`).
