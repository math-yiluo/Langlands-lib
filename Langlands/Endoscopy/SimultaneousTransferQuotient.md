# Separation by orbital evaluations

`Langlands.Endoscopy.SimultaneousTransfer.orbitalQuotient` proves
[`QuotientStatement`](SimultaneousTransfer.md#orbital-coordinates-and-descent)
for every family `A : Tests`. Write $O_i$ for `A.orbital i` and $q$ for
`A.classOf`. The argument applies equally to the invariant and stable
quotients because both use the joint kernel of their chosen orbital forms.

The map $q$ is the canonical projection onto `A.Q`. By `Submodule.ker_mkQ`,
its kernel is `A.kernel`, the submodule $K=\bigcap_i\ker O_i$. This is
`Tests.ker_classOf`. For two tests $f,g$, `Tests.classOf_eq_iff` gives

$$
q(f)=q(g) \iff f-g\in K
  \iff \forall i,\ f-g\in\ker O_i
  \iff \forall i,\ O_i(f)=O_i(g).
$$

The first and last steps use `LinearMap.sub_mem_ker_iff` for $q$ and for each
$O_i$, respectively. The middle step expands membership in the intersection.

Now take $x,y$ in `A.Q` with equal evaluations at every index. Surjectivity
of `A.kernel.mkQ` gives representatives $x=q(f)$ and $y=q(g)$. Each
`A.eval i` is a quotient lift, so its value on $q(f)$ reduces by definition
to $O_i(f)$, and likewise for $g$. The reverse implication above gives
$x=y$. No finiteness or nonemptiness hypothesis on the index type is needed.
