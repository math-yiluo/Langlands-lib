# Finite splitting fields with a root of order one half

The simple discriminant case of Halleck-Dubé, Lemma 16.20, pp. 158–159, leads to a pair of opposite root values of valuation $1/2$. `RamifiedRootStage` isolates the local field calculation used to put such a pair in the order-two calculation over a finite extension.

A stage is a finite intermediate field $K$ in a separable closure of $F$ with an element $z$ of base valuation $1/2$. Its square belongs to the maximal unramified extension. Every inertia element fixing $z$ fixes $K$ pointwise. The definition allows an unramified part and does not require $K/F$ to be Galois.

`sign` and `moved` show that inertia acts on $z$ by signs and some $\tau$ acts nontrivially. For $x\in K$, `norm_mem` proves $x\tau(x)$ is inertia fixed by checking that an inertia element either fixes or interchanges the two factors. In particular a positive base valuation on $K$ is at least $1/2$, since its double is a positive unramified value. This includes the zero element with valuation infinity.

`integral_iff` uses the spectral valuation to detect the integer ring of $K$. Applying it to quotients shows that comparisons of finite orders in $K$ agree with those of the base-normalized valuation. A uniformizer has the least positive order, so comparison with $z$ gives `uniformizer_half`. Consequently `integral_div_uniformizer` applies to any geometric scalar of valuation at least $1/2$, and `ord_of_one` shows that a base scalar of order one has order two in $K$ by comparison with the square of a uniformizer.
