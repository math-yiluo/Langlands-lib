# Finite rational actions and the twisted Weil trace

This is a special case of the counting problem of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §8.1, pp. 136–138.
It uses the point equation of the quotient and the trace formula for a scheme
with a finite-order automorphism over its ground field. In this case one may
allow a noncommutative finite constant group and use any one-dimensional
character.

Let $k$ be a finite field and $X$ a separated scheme of finite type over $k$.
A homomorphism $A:P\to\operatorname{Aut}_k(X)$ specifies a left action.
`RationalActionPoint A` consists of the morphisms $x:\operatorname{Spec}\bar k\to X$
above the chosen geometric point of the base. `frobenius` acts by precomposition
with the spectrum map of the inverse of $z\mapsto z^{|k|}$. This commutes with
the action by postcomposition, as expressed by `equivariant`.

## Inversion of the twist

In `WeilConjectures.TraceFormula.WeilTrace`, a point of
`frobeniusFixedPoints e 1` satisfies $e\circ x=x\circ\sigma$ for geometric
Frobenius $\sigma$ on the source. The equation for `FixedTwist p` is
$A(p)\circ x\circ\sigma=x$. The equivalence `fixedTwistEquiv` keeps the
underlying morphism and takes $e=A(p)^{-1}$. It uses no finiteness assumption
on $P$.

`twistTrace A ℓ p` takes the alternating stalk trace at the geometric base
point of `weilCompactSupportCohomology` applied to the Weil unit for $e$.
This categorical trace takes values in the endomorphisms of the tensor unit
on the geometric point. `bijective_pointUnitEndRingHom` from
`WeilConjectures.TraceFormula.Basic` identifies those endomorphisms with
scalars in `PadicAlgCl ℓ` by inverting the scalar action.

## Weighted formula

`RationalActionCountStatement` asserts that for finite $P$ the twisted
groupoid is finite and its weighted cardinality is

$$
  \sum_{[(x,p)]}\frac{\chi(p)}{|\operatorname{Aut}(x,p)|}
    = \frac{1}{|P|}\sum_{p\in P}\chi(p)\,\mathrm{twistTrace}(A,\ell,p)
$$

for a prime $\ell$ different from the characteristic and a character into
`(PadicAlgCl ℓ)ˣ`. The explicit prime characteristic hypothesis matches the
Weil construction and holds for every finite field. Each $A(p)^{-1}$ has
finite order, as required by `ProEtale.CondensedRing.weilPointCount` in
`WeilConjectures.TraceFormula.Statement`. That theorem identifies the
corresponding trace with the fixed-point count. Summing fixed-point counts
with character weights and dividing by $|P|$ is the finite action formula
for the groupoid of twisted points. The displayed result concerns this
groupoid and the Weil traces of the individual automorphisms. Identifying
them with traces on a single isotypic summand requires a further comparison.
