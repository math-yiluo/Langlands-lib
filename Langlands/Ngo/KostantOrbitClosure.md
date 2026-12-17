# Recognizing the section orbit by specialization

Let $U$ be the image of the orbit map of the section, assumed smooth into
the Lie scheme. For a point $x$ over an algebraically closed field $K$,
put $y=\epsilon(\chi(x))$. `Langlands.Ngo.mem_sectionOrbit_of_closure`
proves that $x$ lies over $U$ if its stabilizer has dimension equal to the
rank and every $K$-rational translate of $x$ belongs to the closure of the
orbit of $y$ in the Lie scheme over $K$.

## Rational translates

`exists_act_section_of_mem` lifts a geometric point over the image of a
locally finite type section orbit to a rational point of its fibre. The
section identity and invariance recover the parameter of the lift as
$\chi(x)$. Consequently membership is invariant under translation by
$G(K)$, using the group law and the inverse. Also, to check that the
whole range of `orbitOver` lies in a closed subset it suffices to check
rational translates. Otherwise the inverse image of the open complement
in $G_K$ would be nonempty and would contain a rational point.

## The dimension argument

The preceding test gives the containment of orbit closures required by
`orbitOver_closure_eq`. The dimension of the stabilizer of $y$ is the
rank by `dim_stab_section`, so the two closures coincide. If $x$ lay
outside $U$, every rational translate would lie over the complement of
$U$. This complement is closed because smooth maps are open. Pull it back
to the Lie scheme over $K$ and apply the rational translate test again.
It must contain the entire closure of the orbit of $x$, hence also $y$,
contradicting that $y$ is a section value.
