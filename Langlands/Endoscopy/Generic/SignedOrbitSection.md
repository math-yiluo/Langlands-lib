# A local section through the opposite shift

`SignedOrbitSectionStatement` applies to the fixed group of the signed
inverse transpose twist on $\mathrm{GL}_{n+1}(E)$ for a finite extension
of complete nontrivially normed fields $E/F$ in characteristic zero with
an involutive $F$-automorphism of $E$. Let $S$ be the signed adjoint.
A Hausdorff group $H$ embeds topologically as the fixed group and acts on
a topological space $T$. Let $i:T\to M_{n+1}(E)$ be continuous, injective
and equivariant for conjugation, with $S(i(v))=-i(v)$. Suppose $i(z)$
is the opposite unit shift.

Then $i(z)$ is nilpotent with nonzero $n$-th power. There is a function
$a:T\to H$ continuous at $z$ with $a(z)=1$. For every $v$ sufficiently
near $z$ with $i(v)$ nilpotent one has $a(v)\cdot z=v$. This holds in
particular on the orbit near $z$, giving the section condition for
`Tempered.OrbitPatchLiftStatement`. If $i(v)$ is nilpotent and $v$ lies
outside the orbit of $z$, the closure of the orbit of $v$ excludes $z$.

The result uses `SignedShiftStatement` for the nilpotence index and
`SignedTraceStatement` for the anti-involution in `IsometrySectionStatement`.
With form matrix $1$ the isometry condition for $S$ is exactly the fixed
group equation. The section also gives the exclusion needed for distributions
supported in closures of other nilpotent orbits.
