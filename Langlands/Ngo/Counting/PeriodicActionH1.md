# First cohomology from a periodic automorphism

`PeriodicActionH1Statement` is an internal form of the procyclic evaluation
argument for the geometric Picard points in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Lemma 8.2.4. It uses the locally constant
cocycle model of first cohomology and allows separate universes for the
acting group and the coefficient group.

Let \(\Gamma\) be a compact topological group with an element \(F\)
satisfying `IsZHatGenerator`. Its powers are dense, and for every positive
integer \(n\) there is a homomorphism to \(\mathbb Z/n\) with open kernel
sending \(F\) to \(1\). Let \(P\) be an abelian group with an automorphism
\(s\) for which each element has a positive period. The period can depend
on the element.

`ExtendsPeriodicAction` prescribes \(s\) as the action of \(F\) and
requires all orbit maps to be locally constant. Such an action by group
automorphisms exists and is unique pointwise. For every such action there
is a unique group isomorphism
\[
 H^1_{\mathrm{lc}}(\Gamma,P)\;\simeq\;
 \big(P/\{x\,s(x)^{-1}:x\in P\}\big)_{\mathrm{tors}}
\]
whose value on the class of a locally constant cocycle \(z\) is represented
by \(z(F)\). `EvaluatesPeriodicH1` expresses this last formula. In the
finite-field application \(F\) is geometric Frobenius and periodicity is
needed on the quotient by integral points.
