# Central units between rational representatives

`Langlands.Stabilization.Geometric.UnipotentUnitFibreStatement` compares
two `Descent.RationalOrbit` data $a,b$ for the same global K-group,
central character and set of places $S$. Fix a family of levels on the
components, hyperspecial outside $S$. Suppose the orbital indices of $a$
and $b$ in a given distribution basis agree and the common index belongs
to `D.Γunip`.

Write $x_a,x_b$ for the rational representatives, $s_a,s_b$ for their
semisimple parts and $u_a=s_a^{-1}x_a$, $u_b=s_b^{-1}x_b$. The global
component indices agree. In that component, with central embedding $E$,
there is a unique rational central unit $z$ with the following properties.

* $s_b=E(z)s_a$.
* Some $h$ in the height domain satisfies both
  $x_{b,S}=E_S(z_S)h x_{a,S}h^{-1}$ and $u_{b,S}=h u_{a,S}h^{-1}$.
* If $x_{b,S}=E_S(t)g x_{a,S}g^{-1}$ for a tuple $t$ of local torus
  points and any component point $g$, then $t=z_S$.

Here a rational central unit has image in the specified levels outside
$S$. The Lean equalities retain the component tags so that the comparison
does not require a choice of transport between components.

## Origin

This is the central semisimple case of the comparison of representatives
needed in Arthur, *A stable trace formula I. General expansions*, §2
pp. 27–30 (`arthur-stable-trace-formula-I`). For central semisimple parts,
the conjugation of unipotent factors in the definition of $(G,S)$-equivalence
before (2.4) takes place in the ambient component. In the fibre at a
unipotent label the two rational semisimple factors lift to central units,
and their ratio determines the translation in (2.6). This comparison
does not require that every unipotent label have a rational lift.
