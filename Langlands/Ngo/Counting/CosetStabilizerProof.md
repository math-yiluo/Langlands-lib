# Stabilizers by descent to periodic subfields

`Langlands.Ngo.Counting.cosetStabilizer` proves `CosetStabilizerStatement`.
Let $p$ fix $m$. Apply `periodicCosets` to both models. Choose a periodic
representative $a$ for an integral coset of a lift of $p$, and a periodic
representative $g$ for $D(m)$. Since $\kappa$ kills the integral subgroup,
$\kappa(a)=p$. Equivariance gives $gN(\mathcal O_E)=f(a)gN(\mathcal O_E)$,
so $g^{-1}f(a)g$ is integral.

The product $n$ of the two periods fixes both representatives under the
corresponding iterate. In `powerOfPeriodic`, the fixed field $K$ of
$\tau^n$ is a finite extension of $F$ by `periodicSubfield_finite`.
It is a local field, and `periodicValuativeExtension` ensures compatibility
with the valuation of $E$. The lemma `rationalConjugate_iterate_eq_iff`
descends both representatives to $K$. Naturality in `rationalTowerExtend_map`
and reflection of integrality under extension give the same integral
conjugacy condition over $K$.

Over $K$, the closed immersion induces a closed embedding on rational
points. Conjugating by $g^{-1}$ preserves that property. Thus the inverse
image $W$ of the ambient compact integral subgroup is compact and contains
$a$. The integral subgroup of the source is open, so its intersection
with $W$ has finite index in $W$. By `Subgroup.exists_pow_mem_of_relIndex_ne_zero`
some positive power of $a$ is integral. Extension to $E$ preserves this
integrality. Applying $\kappa$ shows that the same power of $p$ is trivial.
