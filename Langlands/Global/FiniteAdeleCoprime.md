# Coprime pairs of finite adeles

The idempotent `FiniteAdeles.selector S` has value one on the places in $S$
and zero elsewhere. It allows two local choices of a pivot to be combined
into one adelic pivot.

The criterion follows directly from the restricted product definition. Suppose
$x,y$ have no common local zero and at almost all places one of their values
has valuation one (in multiplicative notation). Choose $x$ wherever it has
valuation one. Elsewhere choose $y$ if it has valuation one, and in the remaining
cases choose a nonzero component. The resulting adele has a componentwise inverse
integral at almost all places. Multiplying the two selector coefficients by
that inverse gives the Bézout identity in `FiniteAdeles.isCoprime_of_local`.
Conversely, a Bézout identity excludes common zeros. At every place where both
inputs and both coefficients are integral, the ultrametric inequality forces
one input to have valuation one. Thus `FiniteAdeles.exists_selector_of_isCoprime`
applies the same construction to every coprime pair.

For use with Haar measure, `measurableSet_isCoprime` treats any Hausdorff
σ-compact commutative topological ring with measurable opens on its square.
Projecting the closed Bézout relation gives a σ-compact set, hence a countable
union of closed sets.
