# Two Witt roots of an imaginary quadratic generator

Let $L$ be imaginary quadratic, unramified at $p$. Choose a complex embedding
$\tau$, a geometric coefficient map $\theta$ and a `WittClosure` for a perfect
residue field of characteristic $p$. `WittQuadratic` packages an integral
$x\in L$ and an equation $x^2-tx+d=0$ with integer coefficients. Its two
Witt roots $a,b$ map to the geometric values at $\tau,\bar\tau$ in that order
under the coefficient comparison. Their difference is a unit. This allows
integral eigenspace decomposition without assumptions on ramification in any
larger CM field.

`WittQuadratic.nonempty` chooses $x$ using the separation of reduced
embeddings in `CrystalPeriod.cmResidueEmbedding_injective`. The characteristic
equation over the integers comes from the trace and norm on the free rank two
ring of integers. The distinct geometric values have sum $t$ and product $d$.
These identities survive reduction, so each reduced root has nonzero
derivative, even for $p=2$. Hensel lifting in the Witt ring gives roots with
the prescribed residues. Factoring the polynomial in the algebraic closure of
the Witt fractions identifies each root by its residue.

`frobenius_fixed` and `frobenius_swaps` show that Witt Frobenius fixes the
roots if the geometric permutation fixes $\tau$, and exchanges them otherwise.
The integer coefficients force a permutation of the pair. The zeroth
coefficients determine it, since the inverse geometric Frobenius acts by
$p$-th powers on residues and the two residues are distinct.
