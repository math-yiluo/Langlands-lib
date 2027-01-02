# Source marking at saturation

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1–2, pp. 377–382, study the two subsystems attached to a
pair of torus parameters and the case of equality in the dimension
bound. `DescentSourceMarkingStatement` isolates the source torus argument
at equality, using the presentation of vol. 2, VII.1.1, pp. 749–750.

The statement concerns a realized row `W` for a particular triplet over
a number field. The profile of positive cost and saturation refer to the
same vertex and valid cycle. Four inputs are explicit.

1. `DescentFitsStatement` gives `FullConfiguration W` at saturation.
   Each absolute root is a twist translate of an ambient lift. Thus
   `Row.Realized.left_iff` puts it in `W.left`, hence in `W.first`. The
   exclusion of long roots makes the right side of `OrbitRoot.active`
   equal to one.
   With `Row.Realized.point`, this gives the equation for `a.normRoot`
   at the conorm of `W.t` for **every** absolute root.
2. `ParticularCentreStatement` gives `FullCentre` on the model, hence
   also on the source via `W.source`. In particular the Weyl action fixes
   every coordinate of the form `P.source.present 1 e`.
3. `DescentSourceNormStatement` uses one minimal orbit period and gives
   the geometric factorization \(t=z\,y/\theta(y)\).
4. `DescentSourceTransportStatement` at the pinned origin gives the
   marking of `W.pair`. The central factor acts on the pinned origin,
   giving a presentation with torus factor one. Transport along
   `W.source` returns `Marked p` for the original pair.
   `Row.Realized.raw_mu` preserves this marking before the positive
   system adjustment. The class assertion of the
   transport criterion gives the same fixed torus coordinate for every
   representative.

Consequently the first conclusion is precisely
\(p.\mathrm{mu}=[z\,y/\theta(y),e]\) for some source origin \(e\),
central \(z\) and torus point \(y\). The statement includes exceptional
parameters. It does not assert rationality of the geometric factors,
construct the row or cycle, or identify the dual parameter.
