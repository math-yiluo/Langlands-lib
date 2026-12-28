# Uniform compact types in the height presentation

The passage to simultaneous transfer in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.6.6, pp. 1095–1096, uses the $K$-finite version of transfer and uniform control on compact types. This auxiliary criterion explains how a uniform bound on compact representatives gives a single $K$-finite almost compact representative. It combines the height presentation of V.1.2 with the definition `finiteHeightQuotient`.

Take a smooth height map $H:X\to A$ to a finite dimensional real vector space. Let $N$ be a complex subspace of the compact smooth tests on $X$, preserved by multiplication by $b\circ H$ for every compact smooth cutoff $b$ on $A$. The almost compact quotient identifies two functions if their differences after every cutoff belong to $N$. The maps $r_k:X\to X$ preserve $H$. In the intended application $N$ is the orbital kernel and the index $k$ ranges over left and right compact translations.

`FiniteCutoffsStatement` asserts that a class $q$ in this quotient has a representative whose translates span a finite dimensional space if and only if there is a finite dimensional subspace $W\subseteq\mathbb C^K$ satisfying the following condition. For every $b$ one can choose a compact test $f_b$ representing the cutoff class of $q$ with
\[
   \big(k\mapsto f_b(r_k x)\big)\in W\qquad(x\in X).
\]
This membership is `HasTranslateCoefficients`. The same $W$ works for every $b$ and every $x$. No topology on the index set is needed. Obtaining this uniform space from transfer is a separate input.
