# Naturality of the Jacquet functional at zero

`Langlands.Endoscopy.GenericIntertwining.jacquetNaturality` proves
`JacquetNaturalityStatement`. Write $I(e_z)$ for the map on induced
representations given by `Parabolic.map`.

Fix a section $f_0$ of $I_P(\pi'_0)$. The `lifts` field of the continuation
for $\pi'$ extends it to a $K$-flat family $f_z$. Put $g_z=I(e_z)f_z$.
By `Parabolic.map_eval`, $g_z(k)=e_z(f_z(k))$. For $k\in K$ the vector
$f_z(k)$ is independent of $z$, as is the underlying map of $e_z$. Thus
$g_z$ is $K$-flat for $\pi$.

The identity $\omega\circ e_z=\omega\circ e_0=\omega'$ makes the Jacquet
integrands of $g_z$ and $f_z$ equal pointwise on the common cell, with the
same inverse character factor. On $A\subseteq A'$ the integral of $g_z$
therefore converges absolutely to $\Omega'_z(f_z)$.

The function $z\mapsto\Omega'_z(f_z)$ is analytic on $S'$ and hence on
$S\subseteq S'$. For the first continuation, `JacquetCell.Continues.eval_zero`
applies the identity theorem on the connected set $S$, using agreement on
the nonempty open set $A$. This gives
$$\Omega_0(I(e_0)f_0)=\Omega_0(g_0)=\Omega'_0(f_0).$$
Since $f_0$ was arbitrary, the two linear functionals coincide.
