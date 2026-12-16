# From one Frobenius equation to a continuous cocycle

Let \(G\) be a commutative group scheme acting on \(X\), both locally
of finite type over a finite field \(k\). Assume that every geometric
stabilizer over \(\bar k\) is quasi-compact. Write \(\Gamma\) for
\(\mathrm{Gal}(\bar k/k)\) and \(\sigma\) for geometric Frobenius.

`pointModule` is \(G(\bar k)\) with its coefficient action, written
additively as an integral representation. `pointCocycles` uses the
continuous cochain complex of this representation. `cocycleValue`
returns a value in multiplicative notation and `pointClass` takes the
class in `pointH1`, the multiplicative form of continuous \(H^1\).

`SchemeCocycleStatement` asserts that the representation is smooth and
that for each object \(t=(x,p)\) of `SchemeTwists` there is a unique
continuous cocycle \(z_t\) with \(z_t(\sigma)=p\). It satisfies
\[
 z_t(g)\,g(x)=x \qquad (g\in\Gamma).
\]
If \(h\) labels an arrow \(t\to t'\), then
\[
 z_{t'}(g)=h\,z_t(g)\,g(h)^{-1}.
\]
The function \(t\mapsto [z_t]\) is an arrow-invariant weight with values
in continuous \(H^1(\Gamma,G(\bar k))\).

This is the cocycle step in interpreting the twisted points and their
classes in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1,
pp. 136–137 and §§8.1.9–12, pp. 138–140. Iterating \(p\sigma(x)=x\)
through a period of \(x\) produces a stabilizer element. Its finite
order forces the class of \(p\) in the coinvariants to be torsion,
the condition for \(p\) to occur as a continuous cocycle value.
The density of the powers of \(\sigma\) explains why the value at this
one element determines the cocycle. The statement makes no choice of
field of definition for the point or the cocycle.
