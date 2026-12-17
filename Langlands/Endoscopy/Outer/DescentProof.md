# One matching triple for three finite families of traces

`Langlands.Endoscopy.Outer.descent` proves
[`DescentStatement`](DescentStatement.md). It starts with the matching
isolating Lie tests $f,g,h$ supplied by the hypothesis. The analytic inputs,
including the local character expansions and compatibility of matching with
inverse Fourier transform, are also hypotheses.

## Recovering the traces on one chart

Write $u=D.\mathrm{inverse}(f)$, $S_n$ for contraction, $\mathcal F$ for
Fourier transform and $T_n u$ for `D.test n u`, the lift of $S_n u$.
The lemma `isolates_shrink_inverse` uses `Chart.Laws` and isolation of $f$
to obtain, for every $n$,
$$
 M(\mathcal F S_n u)=M(\mathcal F u)=M(f)=1,\qquad
 M_k(\mathcal F S_n u)=c_{k,n}M_k(\mathcal F u)=c_{k,n}M_k(f)=0.
$$
Here $M$ is the chosen regular integral. The second equality chain covers
every entry in `other`, including any other regular orbits. The scalars
$c_{k,n}$ can be arbitrary.

Fix a trace $\pi_j$. For this single $u$, its expansion holds at every
sufficiently large depth. With $d=D.\mathrm{jacobian}$ and regular
coefficient $d a_j$, substitution gives
$$
 d\,\pi_j(T_n u)=(d a_j)\cdot 1+\sum_k b_{j,k}\cdot 0=d a_j.
$$
Since $d\ne 0$, cancellation gives $\pi_j(T_n u)=a_j$.
The lemma `eventual_traces` uses `Filter.eventually_all` to make this
simultaneous over the finite index type, also allowing an empty family.

## Matching and choosing the depth

Take $v=E.\mathrm{inverse}(g)$ and $w=F.\mathrm{inverse}(h)$.
`FourierTransfer` gives Lie matching for $u,v,w$. At sufficiently large
$n$, the three `Inside` formulas and the joint `Outside` formula hold for
these fixed tests at every group parameter $t$. If `coord n t = some r`,
write $s_D,s_E,s_F$ for the scales at $n$ and $I_A,I_B,I_C$ for the Lie
orbital functions at $r$. The source group orbital value is
$$
 s_D I_A(u)=(s_E s_F)(I_B(v) I_C(w))
            =(s_E I_B(v))(s_F I_C(w)),
$$
the product of the two target values. If `coord n t = none`, the source
value and at least one factor vanish, which gives the same matching identity.

Finally, intersect this eventual matching condition with eventual source
support and the three conclusions of `eventual_traces`. A single depth in
this intersection gives the three lifted tests and every required equality.
