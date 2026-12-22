# Transport of quotient measures through the central covering charts

This is a change of variables for the quotient integrals used in
Waldspurger §4.4 and §5.4. A `CentralProjection.QuotientMotion` from
$T\backslash G$ to $T'\backslash G$ is given by $g\mapsto l\alpha(g)$,
where $\alpha$ is a topological group automorphism and conjugation by
$l$ after $\alpha$ identifies the stabilizers.

`preserves` treats the original orbits. The group Haar measure is
bi-invariant and preserved by $\alpha$. The stabilizer measures give
mass one to the respective largest compact subgroups. Their transport
follows from the topological isomorphism of stabilizers. Transporting
the compatible quotient measure first by the conjugated automorphism
and then by right translation gives the claimed change of variables.

For a central covering homomorphism $j:H\to G$, suppose the analogous
motion on the covering group is $h\mapsto b\beta(h)$. If
$\alpha j=j\beta$ and $l\alpha(a)=a'j(b)$, `square` proves commutation
with the charts represented by $a$ and $a'$.

`on_cover` starts with preservation on the original quotient and the
two `NormalizedHaar` comparisons. Each open chart pushes the covering
measure to the restriction of the original measure to its range.
The commuting square identifies the two ranges under the original
motion. Injectivity of pushforward by the second chart now gives
preservation on the cover. This argument imposes no additional
normalization on the covering stabilizers.
