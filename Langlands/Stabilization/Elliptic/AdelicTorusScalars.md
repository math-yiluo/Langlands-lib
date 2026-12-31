# Scalar interpolation at a finite Galois level

Let $E/F$ be a finite Galois extension of number fields inside the chosen
algebraic closure. Write $G=\operatorname{Gal}(E/F)$. At every finite or
infinite place $p$, write $K_p$ for the completion, $\Omega_p$ for its
algebraic closure and $j_p:E\to\Omega_p$ for the restriction of the standard
embedding. The homomorphism $d_p$ is the restriction of the decomposition
map to this finite level. At a finite place the embedding selects a place
$w$ above $p$ and induces an embedding $E_w\to\Omega_p$.

The module derives an interpolation criterion for the local projections
in `AdelicTorusLocalization` after restricting the first factor to $E$.
The projection `atPlace` at $(p,g)$ sends $a\otimes b$ to
$j_p(g(a))b_p$. These projections together are injective (`atPlace_ext`).
`atPlace_glue` constructs a tensor with prescribed values $f_p(g)$ if
$\tau(f_p(g))=f_p(d_p(\tau)g)$ and the values lie in the image of the
valuation ring of $E_w$ at almost every finite place, simultaneously for
all $g$. `eventually_atPlace` proves integrality for each fixed $g$ by
tensor induction. An element of $E$ is integral at almost all $w$, and
passing to the underlying places preserves finiteness of exceptions.

The proof uses a basis $b_i$ and its trace dual $b_i'$. The matrices
$M_{gi}=g(b_i)$ and $N_{ig}=g(b_i')$ satisfy $NM=1$ by the trace formula,
which suffices for injectivity upon expanding a tensor in the basis.
Their index sets have the same cardinality by Galois theory, so $MN=1$
as well. For interpolation the formula
$$c_{i,p}=\sum_{g\in G} j_p(g(b_i'))f_p(g)$$
gives a value fixed by the local Galois group by reindexing the sum.
It therefore descends to $K_p$. Each coefficient is integral almost
everywhere by finiteness of $G$ and the criterion for membership in the
valuation ring after extending completions. The coefficients thus define
adeles $c_i$. The identity $MN=1$ recovers the prescribed values from
$\sum_i b_i\otimes c_i$.

`uAt_ext` and `uAt_glue` give the corresponding results for units written
additively. The local condition uses the image of the valuation units
under `uInc`. A unit belongs to this image precisely when it and its
inverse both satisfy the ring condition (`mem_uInc`), by injectivity of
the completion embedding and multiplicativity of the valuation. Interpolate
both families and use joint injectivity to verify the inverse relation.

The construction allows the number fields in any common universe. For the tensor products of additive unit groups and lattices, `Z` denotes the integers lifted to that universe.
