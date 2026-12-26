# Recovering epsilon factors from the Weil representation

`archimedeanEpsilonInvariance` proves `ArchimedeanEpsilonInvarianceStatement`. The closed product formulas `coe_complexEpsilon` and `coe_realEpsilon` involve the rank, a determinant and a phase. The comparison uses the composite intertwiner from the first block model to the second. It preserves rank, trace and determinant.

## Phase from traces

The characters $z\mapsto z^k$ of the unit circle are distinct. For $k\ne l$, evaluating at $\exp(i\pi/(k-l))$ makes the quotient equal to $-1$. By linear independence of monoid homomorphisms the corresponding linear combination map on finitely supported families is injective. Compose a linear left inverse with the linear combination map for the values $|k|$. The resulting functional $D$ takes $z^k$ to $|k|$ and only its values on the span matter.

For a complex presentation the trace $T$ restricted to the circle is the sum of the character modes. The standard phase is $i^n$ where $n=D(T)$. For a real presentation restrict the trace to the same circle inside the complex subgroup and retain also the trace $T_j$ at the other component's generator $j$. The phase is $i^n$ with

$$2n=D(T)+\dim V-T_j.$$

A real character of parity $p$ contributes the constant mode and has trace $1-2p$ at $j$. An induced block of weight $k$ contributes the two modes $k,-k$ and has trace zero at $j$, by the two coordinate action matrices. Thus its contribution to $n$ is $|k|+1$, including for $k=0$. The proof adds the identities by induction over the block list and compares the two natural exponents in $\mathbb C$.

## Determinant and scaling

Complex character values multiply to the determinant by the direct sum formula. For a real block the multiplier at the abelian coordinate of $w$ is the determinant at $w$. For inductions the diagonal action at $z$ has determinant $\chi(z\bar z)$, and the off-diagonal action at $j$ has determinant $-\chi(-1)$. These computations give both components, then the direct sum formula gives `ArchimedeanPhase.real_det`. Surjectivity of real abelianization covers every real scale. Replacing rank, determinant and phase in the closed formulas proves the result for every allowed measure and spectral parameter.
