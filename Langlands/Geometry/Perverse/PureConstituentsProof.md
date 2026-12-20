# Weight filtrations by induction on simple constituents

`pureConstituents` uses the finite length and weight arguments of
Beilinson, Bernstein and Deligne, *Faisceaux pervers* (1982), 4.3.1(i),
5.3.5–6, 5.4.1 and 5.4.4–5 (pp. 112–113, 136–137 and 141–142).
Let $X$ be separated of finite type over a finite field of characteristic
different from $\ell$. Fix an embedding $\iota$ of the coefficient field
into $\mathbf C$. The hypothesis `PureConstituents` requires each simple
quotient of each subobject to be arithmetically pure for some real weight,
which may vary with the quotient.

First, a condition on simple subquotients passes to subobjects by composition
of monomorphisms. It passes to quotients by pulling a subobject of the
quotient back along the epimorphism and using that epimorphisms are stable
under pullback in an abelian category. Hence for a short exact sequence
$0\to A\to B\to C\to0$ the condition on $B$ implies the condition on
both $A$ and $C$. The lemma `LengthInduction.of_simple_subquotients`
applies `LengthInduction` to the implication from the condition to an
isomorphism-invariant, extension-closed property $Q$ containing zero.
The simple case uses the identity maps to exhibit a simple object as its
own subquotient, so it suffices to show $Q$ for simple objects satisfying
the condition.

Apply this to the existence of a weight filtration in the arithmetic
perverse heart. `arithmeticExtVanishing` gives `PureExtVanishing` in degree
zero, so `weightFiltration` supplies the closure properties, using
`heart_shortExact_iff` to convert short exact sequences to triangles.
For a simple pure object the zeroth iteration of the extension product
already supplies the single factor in `HasPureFactors`. Consequently
`finiteLength` gives `PureConstituents.filtration`, a finite filtration
with pure factors of nondecreasing weight.

For a complex $K$ assume the constituent condition on each ${}^pH^i(K)$.
Applying the lemma in every degree gives `FilteredPerverseCohomology`.
If in addition $K$ is arithmetically pure of weight $w$, then
`filteredWeightBounds` gives `GradedPure`, so ${}^pH^i(K)$ has weight
$w+i$. Write $L$ for the pullback of $K$ to the algebraic closure.
By `geometricSplitting`, the connecting maps of the successive perverse
truncations of $L$ vanish. For any perverse bounds $a,b$ on $K$ this
also gives an isomorphism

$$
 L\cong\bigoplus_{i\in [a,b]\cap\mathbf Z} {}^pH^i(L)[-i].
$$

This conclusion concerns the geometric pullback. The theorem makes no
assertion of a splitting over the finite field.
