# Uniqueness of lifts to the two logarithm groups

This is a derived step for transporting the logarithmic cup in the normalization problem of Mœglin–Waldspurger I.6.3 (13), p. 164. It concerns homomorphisms defined on a divisible group. It does not assert uniqueness of a logarithm of an individual point.

`LogScalars` identifies the scalar logarithms with the additive group of $\mathbb C$ and requires kernel elements to have integral coordinate. `standard` proves this for the phase in `LatticeExponential` by the kernel formula for the complex exponential with parameter $2\pi i$.

In these coordinates all nonzero integer powers are bijective. A scalar homomorphism on a divisible group taking values in the periods is trivial. Indeed, for the integer coordinate $k$ of its value at $x$, every nonzero integer $n$ divides $k$ by taking an $n$th root of $x$. Taking $n=|k|+1$ gives $k=0$.

The simply connected logarithm group is divisible by the simple coroot presentation, and for a finite root datum the adjoint one is divisible by surjectivity of the cover. The projection on logarithms is also injective by multiplying the simple pairing matrix by its adjugate and cancelling the nonzero determinant power.

`unique₁` compares homomorphisms into the adjoint logarithm group which agree after exponentiation. Apply each root to their quotient and use the scalar argument, then separate adjoint points by roots. `unique₀` follows by projecting to the adjoint group, using compatibility of the exponential with both covers, and applying injectivity of the logarithmic projection.
