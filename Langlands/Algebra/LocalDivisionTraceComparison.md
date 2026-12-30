# Local division trace comparison

`Langlands.CentralDivision.localDivisionTraceComparison` proves
`LocalDivisionTraceComparisonStatement`. The calculation uses cyclic
coordinates and keeps the linear traces throughout.

Choose the cyclic Galois subfield $L/K$ of degree $d$ supplied by
`exists_localDivision_fullResidue_reducedDegree_cyclic_subfield` and a
generator $\sigma$ of its Galois group. With $\iota$ the inclusion, the
unit $j$ from `implementingUnit` satisfies $j\iota(x)=\iota(\sigma x)j$.
`algebraMap_cyclicParameter` gives $j^d=c$ for $c\in K^\times$.
A splitting chart identifies the reduced trace with matrix trace after
scalar extension. Thus it takes $1$ to $d$ and is cyclically invariant.
These data give `divisionModel`. For `splitModel`, embed $L$ in its
endomorphism algebra by multiplication and use $\sigma$ itself as generator.
Here the parameter is $1$ and the trace is the ordinary linear trace.

Apply the isometries of `Langlands.Algebra.CyclicTraceIsometry`. In odd
degree this identifies the two forms directly. For $d=2m$, the generator
has order $d$, so $\tau=\sigma^m$ is a nonidentity involution. The
isometry exchanges the middle coefficient with the additional coordinate,
contributing the two multiples of $\operatorname{Tr}_{L/K}(y\tau(y))$.

To see that $c$ is outside the image of $y\mapsto y\tau(y)$, suppose
$y\tau(y)=c$. Then $(\iota(y^{-1})j^m)^2=1$. In a division ring such an
element is $1$ or $-1$, with nonzero reduced trace in characteristic zero.
But `CyclicTrace.Model.trace_zero` gives trace zero since $\sigma^m\ne1$.
This contradiction establishes the non-norm condition without a choice of
valuation for the scalar.
