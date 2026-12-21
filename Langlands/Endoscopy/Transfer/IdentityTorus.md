# Identity transfer on a torus

`Langlands.Endoscopy.Transfer.IdentityTorus.IdentityTorusStatement` specializes the full orbital integral and the matching relation to the identity datum. The formulas come from Kottwitz and Shelstad, *Foundations of Twisted Endoscopy* (1999), §5.5, pp. 70–71, in particular (5.5.1). The singleton calculations and uniqueness assertion are consequences of those conventions.

## Full quotient

The first part works for any commutative topological group with the indicated Borel and countability hypotheses, including the local points of a torus. With identity automorphism the stabilizer of $p$ is the whole group $A$. For Haar measure $dg$ and a compatible centralizer measure giving quotient mass one, the ordinary orbital integral of any complex function is

$$O_p(f)=\int_{A\backslash A} f(x^{-1}px)\,d\dot x=f(p).$$

The quotient is a singleton. A nontrivial twisting character fails the centralizer condition. The zero extension in [Orbital](Orbital.md) gives zero in this case. In §5.5 the integral is only defined for a character trivial on the centralizer.

## The matching equation

For a nonarchimedean local field of characteristic zero, use a commutative group scheme $T$ with the `Source`, `NormData` and auxiliary `Stable` data of [Matching](Matching.md). The source includes connected reductivity. All three charts are the identity on $T$. `IdentityData` specifies that the auxiliary projection is the identity on rational points, both characters are trivial, all rational points are regular and strongly ambient-regular, and the norm relation is equality. It also requires `CompatibleMeasures` and quotient mass one on the full source and the auxiliary orbits. These are hypotheses on the given charts and measures. This specialization does not construct the charts from a torus.

Geometric conjugacy of rational points is equality. Every source and stable transversal at $p$ consists just of $p$, and the corresponding integrals evaluate the functions at $p$. For every raw coefficient with $\Delta(p,p)=1$, (5.5.1) therefore becomes

$$SO_p(g)=\sum_{q\sim p}\Delta(p,q)O_q(f)=f(p).$$

Here the sum is over the rational classes in the norm fibre. `MatchesWith` is equivalent to equality of the underlying functions. For every Schwartz–Bruhat function $f$ there is a unique matching member of the auxiliary test space. The two spaces remain separate types, with the equality imposed on function values. This applies in particular to `Matches` whenever `rawFactor` has diagonal value one.
