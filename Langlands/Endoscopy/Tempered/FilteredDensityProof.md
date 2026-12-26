# A weight from commutator trace

`Langlands.Endoscopy.Tempered.filteredDensity` proves
`FilteredDensityStatement`. Write $L_k$ for the filtration of the Lie
algebra. Apply `weightFiltration` to $h$, $x$ and $L$; its hypotheses hold
because $L$ is closed under commutators and contains $h$. Its lifting
conclusion in degree two gives the first assertion: every element of $L_2$
is a commutator $[x,y]$ with $y\in L_0$.

The module also proves three public facts about `weightMaps`:
`weightMaps_mul` (weight shifts add under multiplication),
`weightMaps_anti` (the steps decrease as the shift increases) and
`weightMaps_comm` (the commutator of matrices with shifts $k$ and $l$ has
shift $k+l$).

On $U=L_{-1}$ use the two bilinear forms
$$
 \beta(a,b)=\operatorname{tr}(ab),\qquad
 B_z(a,b)=\operatorname{tr}(a[z,b])\quad(z\in L_2).
$$
By `weightMaps_anti`, $L_0$ and $L_2$ lie in $L_{-1}$. The form $\beta$ is
symmetric, and trace duality in degree two (the annihilator of $L_{-1}$
is $L_2$) shows that its radical is $L_2$. Cyclicity of trace makes each
$B_z$ alternating, hence reflexive. By `weightMaps_comm`, $[z,b]\in L_1$
for $z\in L_2$ and $b\in L_{-1}$; trace duality in degree zero (the
annihilator of $L_1$ is $L_0$) then puts $L_0$ in the radical of $B_z$.
When $z=x$, the lifting conclusion in degree one shows that the
commutators $[x,b]$ with $b\in L_{-1}$ fill $L_1$, and the same duality
gives equality of the radical with $L_0$.

The family is continuous in $z$ at each pair of arguments by continuity of
matrix operations and trace. Conjugation by an invertible matrix preserves
the trace pairing and transports the commutator forms, because it respects
products and preserves trace. Consequently `radicalDensity`, applied to
the inclusions of $L_0$ and $L_2$ in $U$, supplies the weight and its
transformation law, which is `HasConjugationDensity` for
$L_{-1},L_0,L_2$ at $x$.
