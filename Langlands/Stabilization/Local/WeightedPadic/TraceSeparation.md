# Separating endomorphisms by trace distributions

For an admissible representation $\pi$ let $D_\pi(T)$ be the distribution
$f\mapsto\operatorname{tr}(\pi(f)T)$, where $T$ is an arbitrary linear
endomorphism. `traceInsertion` records its linearity in $T$.

`sum_traceInsertion_ne_zero` considers a nonempty finite family of pairwise
inequivalent irreducible admissible representations, with $T_i\ne0$ on each
one. Choose $v_i$ with $T_i v_i\ne0$. Smoothness gives a common compact open
subgroup fixing the finite list of vectors $v_i,T_i v_i$. Its Hecke corner
acts on the finite dimensional fixed spaces by simple modules. These are
pairwise inequivalent by corner determination. Indeed, an isomorphism would
preserve the annihilator of $T_i v_i$ and hence give equivalent group
representations.

Fix an index $j$. The corner contains an element acting as the identity on
space $j$ and as zero on the other spaces, by
`FiniteSimpleTrace.exists_action_projection`. On space $j$ a second element
can realize $x\mapsto\ell(x)v_j$ with $\ell(T_jv_j)=1$ by simple module
density. For the product of the two elements, the full action on space $j$
is $x\mapsto\ell(Px)v_j$, where $P$ is the fixed projection. This follows by
multiplying the corner element on the right by the corner unit. Composing
with $T_j$ gives a rank one map of trace one. All the other traces vanish.
This argument places no invariance requirement on the operators $T_i$.

For an arbitrary index set the sum map from the direct sum of the
endomorphism spaces to distributions is therefore injective. A nonzero
kernel element would contradict the finite result on its support.
`extend_traceInsertion` composes a linear left inverse of the sum map with
the direct sum lift of the prescribed linear maps into a common target.
