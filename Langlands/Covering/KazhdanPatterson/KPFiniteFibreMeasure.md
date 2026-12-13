# Invariant measures by finite fibre summation

`KPFiniteFibreMeasureStatement` abstracts the transfer from a linear quotient to a quotient of a finite central cover. Let $p : X \to Y$ be a measurable surjection from a standard Borel space to a countably separated measurable space. Suppose a finite group $A$ indexes measurable maps $q_a : X \to Z$. For $p(x)=p(x')$ assume there is a $b\in A$ with $q_a(x)=q_{ab}(x')$ for every $a$.

Every nonzero finite measure on $Y$ yields a nonzero finite measure on $Z$. It is invariant under every measurable $S$ on $Z$ admitting maps $T$ on $X$ and $R$ on $Y$ such that $pT=Rp$, $q_aT=S q_a$ for each $a$, and $R$ preserves the given measure.

The proof `kpFiniteFibreMeasure` chooses a representative over each point of $Y$ and sums the Dirac measures at its $q_a$ images, counting repetitions. Right multiplication permutes the indices, so the sum is independent of the representative. Its pullback along $p$ is measurable by evaluation on measurable sets. Measurability therefore descends along the surjection by Mathlib's standard Borel space theorem. Integrating the resulting measure-valued function with `Measure.bind` multiplies total mass by $|A|$. Evaluation on an $S$-preimage replaces the fibre sum by its composite with $R$, leaving the integral unchanged.
