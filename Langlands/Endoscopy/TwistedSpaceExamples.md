# Ordinary and cyclic models of a twisted space

These are internal specializations of `Langlands.Endoscopy.TwistedSpace.ofAut`
to the automorphisms in `Langlands.TraceFormula.TwistedOrbital` and
`Langlands.BaseChange.OrbitalIntegral`. The constructions and their
`IsTopological` witnesses are given here. `OrdinaryStatement` and
`CyclicGLStatement` state the comparisons.

## Ordinary space

`ordinary G` uses $G$ with multiplication on both sides. For a topological
group, `ordinary_isTopological` applies `ofAut_isTopological` to the
identity continuous automorphism. `OrdinaryStatement` specifies the chart
and the continuous adjoint map at $1$ as identities and identifies the
centralizer at each $a$ with `Subgroup.centralizer {a}`. The measure arguments
use `twistedCentralizer (MonoidHom.id G) a`, the presentation in
`TraceFormula.orbitalIntegral`. The ordinary integrand is $f(x^{-1}a x)$.

## Cyclic algebra

Let $F$ be a field, $E$ a commutative $F$-algebra, and $σ$ an $F$-algebra
automorphism of $E$. `sigmaSpace σ n` uses `GeneralLinear n E`, with
$g\cdot a=ga$ and $a\cdot g=aσ(g)$, applying $σ$ entrywise.
`sigmaSpace_isTopological` assumes a topology on $F$ and a topological ring
structure on $E$ with `IsModuleTopology F E`. It uses
`BaseChange.continuous_entrywiseAut` for both $σ$ and its inverse.

`CyclicGLStatement` specializes to `BaseChange.IsCyclicAlgebra σ l` from
`Langlands.BaseChange.Norm`. Thus $E$ is finite reduced of dimension $l$,
$σ$ has order $l$, and its fixed elements belong to the image of $F$.
Cyclicity selects the base change example. The construction itself works
for any such algebra automorphism. At $1$ the chart is the identity and
the underlying adjoint automorphism is `BaseChange.entrywiseAut σ n`.
The centralizer at $a$ is `BaseChange.sigmaCentralizer σ n a`. The comparison
is with `BaseChange.sigmaOrbitalIntegral σ n a ν f`, whose integrand is
$f(x^{-1}aσ(x))$.

## Measures and specialization

Both propositions take a Borel measurable structure on the group, a measure
$μ$ there, a right invariant measure $m$ on the centralizer and a compatible
measure $ν$ on the Borel left quotient. Both assert an equivalence of
integrability of the descended orbit functions and equality of total
integrals for every complex function. In these models the stabilizer
membership predicates reduce to the same formulas on both sides, so Lean
accepts the very same $ν$ in both integrals. No regularity of $a$ or norm
matching is used.

For `h : OrbitalIntegralStatement` at the universes of the given group and
its underlying space, the following terms specialize the general comparison
at coordinate `a` in the two models, respectively.

```lean
h (ordinary G) (ordinary_isTopological G) 1 a
h (sigmaSpace σ n) (sigmaSpace_isTopological σ n) 1 a
```

These applications retain the general chart, automorphism and pushforwards.
The two model statements spell out the comparisons in the original group
coordinates, using the identity maps on representatives.
