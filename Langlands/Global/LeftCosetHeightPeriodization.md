# Height moments of nonnegative periodizations

For a real measurable height \(H\ge 1\) on a second-countable topological
group and a discrete subgroup \(\Gamma\), the function
\(h_\Gamma(g)=\inf_{\gamma\in\Gamma} H(\gamma g)\) is measurable by
countability. It is invariant under left translation by \(\Gamma\) and
bounded above by \(H\) at every point.

The proof selects representatives from the Borel set \(H\le 2h_\Gamma\),
which meets every orbit by the definition of the infimum. More generally, to
choose representatives in a Borel set meeting every orbit, intersect it with
a countable open cover on which the quotient map is locally injective. For
each orbit take its point in the first patch it meets. Saturations of the
Borel patches are Borel since the subgroup is countable.

Let \(\Lambda\subseteq\Gamma\), let \(f\) be measurable, nonnegative and
left \(\Lambda\)-invariant, and let \(P_f\) be its periodization over
\(\Lambda\backslash\Gamma\). On the resulting fundamental domain \(F\),
every natural degree \(N\) satisfies
\[
  \int_F H(g)^N P_f(g)\,d\mu(g)
  \le 2^N\int_{\Lambda\backslash G} h_\Gamma(g)^N f(g)\,d\bar\mu(g).
\]
Here \(\mu\) is left invariant and \(\bar\mu\) is its induced discrete
quotient measure. The factor \(h_\Gamma^N\) can be taken inside the
periodization because it is left \(\Gamma\)-invariant. Nonnegative unfolding
then gives the quotient integral. This is a derived measure-theoretic
consequence of `LeftCosetSpace.lintegral_nonnegativePeriodization_eq`.
