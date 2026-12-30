# Covolume of a stabilizer on a contributing orbit

`OrbitCovolumeStatement` is a measure-theoretic step for passing from the
rational orbits in the integral of Waldspurger, *Le lemme fondamental
implique le transfert* (1997), §10.9, p. 223, to orbital integrals. In
that application \(G\) is the norm-one adelic group, \(C\) is the
stabilizer in \(G\), and \(L\) consists of its principal points.

Let \(G\) be a second countable locally compact Hausdorff group and
\(L\le C\le G\) with \(L\) discrete and \(C\) closed. Use Borel
measures on \(G,C\) finite on compact sets, with the measure on \(C\)
right invariant. Take compatible quotient measures \(\nu_L,\nu_C,\nu_D\)
on \(L\backslash G,C\backslash G,L\backslash C\), respectively, using
counting measure on \(L\) in both occurrences. Compatibility has the
meaning of `QuotientIntegration.IsCompatible`.

Suppose \(F:G\to\mathbb C\) is continuous, left \(C\)-invariant, and
integrable on \(L\backslash G\). If \(F\) takes a nonzero value, then
\(\nu_D(L\backslash C)\) is finite. In every case \(F\) is integrable
on \(C\backslash G\) and

\[
\int_{L\backslash G} F\,d\nu_L
=\operatorname{toReal}(\nu_D(L\backslash C))
 \int_{C\backslash G} F\,d\nu_C .
\]

For \(F=0\) the formula uses Lean's convention that `toReal` of
infinity is zero. The finiteness implication uses a nonzero value of
the integrand, so it applies even when cancellation makes the integral zero.
