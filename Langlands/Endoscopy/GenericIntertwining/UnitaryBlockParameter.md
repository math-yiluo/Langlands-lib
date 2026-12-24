# The unitary parameter and its central character

`UnitaryBlockParameterStatement` concerns a quasi-split unitary group over a p-adic field $F$. The quadratic field is given both as $D$ in the common closure and as a p-adic field $E$ identified with $D$ over $F$. Assume a full general linear correspondence over $E$ and `QuasiSplitUnitary.IsTemperedLeviParameter` for the inducing representation $\pi$. This includes the actual inducing model and the parameters $X$ at its restricted weights. The residual unitary degree is the size of the middle interval.

Take a realization of the standard frame over the base field in the common closure and a path starting with the positive weights of the Levi. Prescribe continuous Weil–Deligne pairs satisfying `ArthurNormalization.UnitaryBlockPairs` for an outside lift, with the mixed inductions and signed Asai factors specified there. Fix the local constants, including a Weil lift of minus one, and any quadratic splitting with field $D$.

There exists a `PadicClassical.Parameter` for the path with exactly this splitting and pair family. Its torus $t$ gives the action of every split central cocharacter $y$ at minus one on the actual representation,

$$\pi(y(-1))v=t(y)v.$$

Here evaluation uses the chosen realization, and the value of the additive homomorphism into `Additive ℂˣ` is read multiplicatively. The parameter supplies the opposite pair equivalences, pinned bases and Levi actions on the returning roots required in the classical scalar calculation.

This is the unitary parameter construction for the cocycle in AGIKMS v3, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. It separates the block calculation and central action from the composition of the intertwining operators.
