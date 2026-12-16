# Stabilizers along a section of an invariant map

Let $G$ be a group scheme acting on $Z$ over $S$. Suppose $\chi:Z\to C$
is invariant under the action and $\epsilon:C\to Z$ is a section. Write
$I\to Z$ for the universal stabilizer. In
`Langlands.GroupScheme.ActionStabilizer`, `sectionOrbit` denotes

$$
  a:G\times_S C\longrightarrow Z,\qquad
  (g,c)\longmapsto g\epsilon(c).
$$

`SectionOrbitStabilizerStatement` says that

$$
\begin{array}{ccc}
 \epsilon^*I & \xrightarrow{\ \mathrm{sectionStabIncl}\ } & G\times_S C\\
 \downarrow && \downarrow a\\
 C & \xrightarrow{\epsilon} & Z
\end{array}
$$

is cartesian in schemes over $S$. Moreover, if $a$ is smooth, the group
scheme obtained by pulling the universal stabilizer back along $\epsilon$
is smooth over $C$. The key point is that the equation
$g\epsilon(c)=\epsilon(c')$ forces $c=c'$ by applying $\chi$.

This is a general criterion for the smoothness step in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.1, pp. 29–30. For the adjoint
action the section is the Kostant section and the pullback is $J$.
Smoothness of the orbit map into the regular locus suffices by composition
with the open immersion. Verification of that hypothesis for a Lie algebra
is a separate geometric problem.
