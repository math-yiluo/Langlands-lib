# The central epsilon class from the ordinary realization

Arthur, *A stable trace formula III*, §3, Proposition 3.1(a), (3.1),
pp. 29–30, describes the local class by its weighted orbital values.
Its traces on height slices occur in the proof of Lemma 4.3, §4,
pp. 56–57. This construction treats the regular values in a pair
of orbital charts. It uses central averaging as in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.2.2, pp. 957–958, after (1). For the ordinary realization see
VIII.4.4 (1), p. 975, and (5), p. 977. The comparison map is a
parameter, with the sign conventions explained in
[PeriodizedEpsilon](PeriodizedEpsilon.md).

Let $P$ be the ambient chart on $G$ and $O$ the Levi chart on $M$.
The central subgroups $C$ and $Z$ carry smooth unitary characters
$\chi$ and $\omega$. Assume compact central height fibres, the
translation laws for the charts and a map $t:C\to Z$ carrying $dc$
to $dz$ with $\chi=\omega\circ t$. The set $V$ of regular Levi
indices used for realization is closed under $Z$-translation.

Write $U_i=(I^E-I)(\operatorname{ev}_i)$, and fix an ambient height
$b(i)$. `centralWeightedDefect` sends a compact central class $f$ to
the function
$$
  i\longmapsto U_i(f_{b(i)}).
$$
Here $f_{b(i)}$ is the ordinary slice of the equivariant extension.
On $V$ assume `IsWeightedSlice` for the defect, which follows also
from the two individual row laws by `IsWeightedSlice.sub`. Suppose
the ordinary epsilon map satisfies `Realizes` with comparison classes
in `periodizableClasses`. For an ordinary input $g$ satisfying the
exceptional germ conditions and projecting to $f$,
`centralWeightedDefect_projection` gives
$$
  U_i(f_{b(i)})=\int_Z\omega(z)\,U_{zi}(g)\,dz
  \qquad(i\in V).
$$
Integrability comes from the ordinary realization. The identity
then follows from [the single height calculation](CentralWeightedSlice.md).
By `periodizedEpsilon_iff` these values determine the average of
$\epsilon g$ among all central almost compact orbital classes.

Choose representatives of the ambient central orbits carrying each
ordinary exceptional class filter to a central exceptional class filter.
`centralEpsilonDescent` applies [the compact section](CentralOrbitalSection.md)
on `tests00`, then the ordinary epsilon map and central averaging on $M$.
`centralEpsilonDescent_iff` characterizes its output by the preceding
values on $V$, since the compact section is a right inverse.
`centralEpsilonDescent_lift` consequently allows any lift $g$ in the
ordinary exceptional test subspace. The filter comparison and the
identification of weighted values on slices are explicit in this
formulation. No identification of the exceptional conditions with
Arthur's Hecke subspaces is made.

For a discrete Levi height group in finite real dimension,
`rapid_centralEpsilonDescent` proves rapid decay on a section of the
height quotient for every matching form in the given family.
`rapid_of_centralWeightedDefect` considers a cuspidal equivariant
representative with the displayed regular values. Assume the Levi
indices used for central compact classes meet every central orbit,
the height factors through a locally constant function of class
parameters, and the representation is admissible, irreducible and
unitarizable with character $\omega$ on $Z$. With the central power
condition and the character expansion in the span of `virtualFamily`,
the theorem gives rapid decay of its trace on those slices. The proof
uses `centralWeightedDefect_projection` on the compact lift and then
`rapid_of_averaged_defect`.
