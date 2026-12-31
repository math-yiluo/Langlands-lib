# From global Hecke nonvanishing to nonvanishing at one place

`heckeLocalNonzero` proves [HeckeLocalNonzeroStatement](HeckeLocalNonzero.md),
the implication from [global nonvanishing](HeckeNonzero.md) to local
nonvanishing. Fix an affine group scheme $G$ locally of finite type over a
number field $F$. Suppose the Hecke datum $D$ has trivial central subgroup
and satisfies `ProductAt` for a finite set $S$ and `SeparatesIdentity`, both
with respect to the chosen symmetries. Take any place $v$, inside or outside
$S$, and a `TestAction` $R$ of the [span of local slices](PlaceTests.md) on a
nonzero Hilbert space. We show that some local test acts by a nonzero operator.

Suppose every local test acts by zero. Write $J$ for the kernel of the
projection at $v$. The subgroup inserted at $v$ commutes with $J$ because
in each coordinate one of the two elements is the identity. Thus
`splitMulHomeomorph` gives a topological group isomorphism
$e(a,y)=\iota_v(a)y$ from $G(F_v)\times J$ to the adelic group. Transport the product
of the given local Haar measure and a Haar measure on $J$ through $e$.
Both factors inherit local compactness and second countability from the
adelic group through their closed embeddings. The global nonvanishing
hypothesis allows this choice of adelic Haar measure for every given local
Haar measure.

Pull the local representation back along the projection at $v$. The new
representation is continuous on the same Hilbert space. For every vector
$u$ the orbit map times a symmetric test $f$ is integrable by continuity
and compact support. Here triviality of the central subgroup turns compact
support modulo that subgroup into compact support.

Change variables by $e$ and use Fubini, integrating first in $a\in G(F_v)$.
For fixed $y\in J$ the inner integral is
$$\int_{G(F_v)} f(\iota_v(a)y)\,\pi_v(a)u\,da.$$
Indeed, the projection sends $e(a,y)$ to $a$. The function
$a\mapsto f(\iota_v(a)y)$ belongs to `localTests` by `Submodule.subset_span`,
so `R.integrated` identifies this integral with the action of that slice
on $u$, which is zero. Thus the zero operators realize all the adelic integrals
and are trace class by `OperatorIdeals.isTraceClass_zero`. The global statement
applied to this adelic test action with the original `ProductAt` and
`SeparatesIdentity` hypotheses gives a nonzero test operator, a contradiction.
