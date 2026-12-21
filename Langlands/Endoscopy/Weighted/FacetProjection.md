# Projecting heights for nested parabolics

Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §5.3(6), p. 1789, uses the projection from the height
space of the smaller parabolic to that of the larger one. The construction
here describes it in the common real frame of the facet charts.

`Transport.heightProjection t e U T` includes the fixed central flat
for the Levi with roots \(U\) into the ambient Euclidean space, then
projects orthogonally onto the fixed central flat for \(T\).
`Inherited.Parabolic.heightVector_projection` gives

\[
 H_Q(x)=\operatorname{pr}_{T} H_{Q'}(x)
\]

for nested parabolics \(Q'\subseteq Q\) with Levi roots \(U\subseteq T\)
and the same special compact. The hypotheses include the map of
parabolics commuting with the two inclusions and the Levi maps, restriction
of the Levi charts, an invariant metric, and restriction of the transport
to \(T\). The theorem takes `HeightDifferenceInvariantStatement` as an
input. It does not construct the inclusions or prove that input.

First, `Transport.projection_eq_geometric` projects a fixed vector to the
geometric centre of the larger Levi. Each descent operator acts isometrically
and permutes that Levi's roots. The operator and its inverse preserve the
geometric centre, so uniqueness of the orthogonal projection makes the
image fixed. This also characterizes it as the projection to the fixed flat.

Next, `Chart.eval_projection` represents the evaluation of a rational
character by its Riesz vector on the ambient Euclidean space. A reflection
of the larger Levi fixes the character by `Chart.reflection_character`.
The reflection acts isometrically, so it fixes the Riesz vector. Evaluating
on the reflected root shows that the vector kills that root. Hence it
lies in the geometric centre and evaluation is unchanged by the projection
of a fixed vector.

Finally `ParabolicPair.height_eq_comp_of_id` identifies the height on
rational characters with the smaller parabolic's height on their pullbacks.
`Chart.Restricts.character` identifies the two restrictions in the common
lattice. Injectivity of character evaluation on the larger Levi's fixed
flat then gives the vector equality.
