# Unitary real forms and highest vectors

`UnitaryForm` records a conjugate-linear involution $b$ of a complex Lie
algebra $Q$ preserving brackets, and the inner product identity
$\langle v,\tau(x)w\rangle=-\langle\tau(bx)v,w\rangle$. The inner product
is linear in its second argument. The space need not be complete.

For a locally finite representation, `UnitaryForm.hasDisjointSubspaces`
proves the complement property used in `VoganLieWeyl`. Given a proper
invariant subspace $D$, take a finite dimensional invariant space $E$
containing a vector outside $D$. The orthogonal complement of $D\cap E$
inside $E$ is nonzero by the orthogonal projection theorem. It is disjoint
from $D$, and the inner product identity gives invariance. This argument
only projects onto a finite dimensional subspace.

Now let $H$ be a subalgebra preserved by $b$ and choose $X\in H$ with
$bX=-X$. A weight $\alpha$ transforms under $b$ into
$h\mapsto\overline{\alpha(bh)}$, so `bar_opposite` carries the sum of the
negative root spaces into the sum of the positive ones. For a highest vector
$v$ of weight $\mu$, applying the inner product identity at $(v,v)$ gives
$-\overline{\mu(bt)}=\mu(t)$ for $t\in H$. It follows that the functional
$w\mapsto\langle v,w\rangle$ transforms by $\mu$ on $H$ and kills images of
negative root vectors.

`UnitaryForm.not_acyclic_of_highest` applies this to a restriction along
$j:Q\to L$. If each $a\in A$ decomposes as $j(t)+j(y)$ with $t\in H$,
$y$ in the negative root sum and $\chi(a)=\mu(t)$, the functional is
$(A,\chi)$-covariant and nonzero. `not_acyclic_of_covariant` gives
nonvanishing in the resolution. These are internal consequences of the
inner product identity and the scalar covariant criterion.
