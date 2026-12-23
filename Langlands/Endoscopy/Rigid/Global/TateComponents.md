# From compatible classes to a simultaneous lift

The two inputs to Tate's diagram in Kaletha, *Global rigid inner forms*
(2018), §3.1, are cohomology classes. Here the coefficients have been
mapped to the full idèles $J(E)$ and their class group $C(E)$.
`Index.TateComponents` takes a representative $g$ on the global group
and representatives $l_v$ on the decomposition groups. For every $v$,
`restrictGlobal` and `projectLocal` must give equal classes in ordinary
$H^2(D_v,C(E))$. The comparison is expressed in Mathlib's group
cohomology with the action restricted through the chosen lift.

`exists_local` replaces $l_v$ by a cohomologous cocycle whose projection
is the restriction of $g$. Write $p$ for the projection onto idèle
classes. Equality of the two classes gives a cochain $t$ such that

$$
g(d,e)t(de)=t(d)\,d(t(e))\,p(l_v(d,e))
$$

on $D_v$, writing $g$ for the restricted cocycle. Evaluating at $(1,1)$
shows that $t(1)=1$. Choose a lift $b$ to idèles with $b(1)=1$ and put

$$
l'_v(d,e)=b(d)\,d(b(e))\,l_v(d,e)/b(de).
$$

The cocycle identity follows by clearing denominators and applying that
of $l_v$. The cochain $b$ witnesses equality of the two local classes,
and applying $p$ to the formula gives $g(d,e)$.

`TateComponents.strict` chooses these corrected representatives on each
orbit. `TateComponents.lift` then applies `TatePair.assemble`. The
projection theorems `lift_global` and `lift_local` recover the prescribed
global representative and the original local cohomology classes. This
establishes existence for compatible inputs. It does not select the
fundamental classes or address uniqueness of the resulting class.
