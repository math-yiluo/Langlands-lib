# Separating the finite factors of the adelic tests

`KPArchRadial.finiteLinearTensor` multiplies the local tests at finite places
on the finite component of an adele. In `linearTensor_split` the local factors
are one on the specified subgroups at almost all places. The restricted
product condition then ensures that only finitely many factors differ from
one at each point. Splitting the product over the two kinds of places gives
the finite tensor times the product of the infinite evaluations.

For a cocycle datum $D$, character $\chi$ and finite local tests $t_v$,
`finiteCoverTensor` on the purely finite subgroup is
$$
 b\longmapsto \chi(b_{\rm left})\prod_{v\text{ finite}}
 t_v(s_v(b_{\rm right,v})),
$$
where $s_v$ is the section with coefficient one. The character records the
coefficient in the common central subgroup of the two pure factors.

`restrictedTensor_split` follows from the transformation and evaluation
laws for genuine restricted tensors. Assemble the infinite component from a
family at infinity and lift the finite linear component by the sections
$s_v$. The latter family is the identity at every infinite place. The two
families multiply to a representative of the product up to the central
coefficient of $b$. Moving the coefficient out by genuineness and splitting
the product gives `kpArchTensor` times `finiteCoverTensor`.

`HasArchPowerFactors.adelicTensors` applies both identities to the trace
tensor factors with prescribed infinite powers over a totally complex field.
The finite character here is the inverse of the given coefficient character.
The formulas express the pullbacks along `linearAssembly` and `coverAssembly`
in terms of the archimedean powers and the finite inputs alone.
