# The tempered normalization from the Jacquet comparison

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, §3.2, pp. 65–66, reduces the tempered case of Theorem 1.9.1 to a
Whittaker equation. `TemperedFromJacquetStatement` states the implication
for a positive rank general linear group over a $p$-adic field. The field
involution $c$ is continuous, the additive character $\psi$ is invariant
under $c$, and $\nu$ is self-dual for $\psi$.

There are two analytic hypotheses, both in `GenericIntertwining.BlockModels`.

* `JacquetExistence` supplies Jacquet families for nonzero Whittaker
  functionals on the inducing tensors of irreducible tempered blocks.
* `TwistedWhittaker` gives the middle square on p. 65. For blocks satisfying
  the twisted matching condition, the normalized intertwiner at zero
  carries the permuted Jacquet functional back to the original one. It uses
  the permutation of the tensor factors and the same self-dual measure.

The conclusion `HasTemperedComparison` takes irreducible admissible
tempered blocks $\pi$ and a permutation $w$ with block equivalences $e$
from the permuted twist to $\pi$. The composite of pinned transport,
permutation and $e$ on the Levi tensor must preserve some nonzero
Whittaker functional (`IsLeviNormalized`). For every twisted value $W$
at zero, there must be a nonzero Whittaker functional $\Omega$ on the full
induction with $\Omega\circ W=\Omega$.

To see the relation with the three squares, write $P$ for pinned pullback,
$R$ for the normalized intertwiner on the twisted blocks $\delta$, and
$I(e)$ for induction of the block equivalences. Suppress the canonical
identifications of the target with the chosen indexing. Then
$W=I(e)RP$. Transfer the Levi functional through the inverse pinned tensor
map and then through the inverse permutation. The resulting functionals
on $\delta$ and $w\delta$ give Jacquet families $\Omega_\theta$ and
$\Omega'$ by the first hypothesis. At zero, the second hypothesis gives
$\Omega' R=\Omega_\theta$. The comparison in `PinnedJacquetStatement`
with the tensor compatibility provided by `IsLeviNormalized` has the form
$\Omega_\theta P I(e)=\Omega'$. Thus $\Omega_\theta P$ is the functional
on the original induction that should be fixed by $W$. The statement
includes the reduction to these two hypotheses. It does not assert either
analytic hypothesis or give the proof of the reduction.
