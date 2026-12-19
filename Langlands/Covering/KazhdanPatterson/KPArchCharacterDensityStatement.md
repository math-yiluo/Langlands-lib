# Archimedean character density on a finite cover

Let \(p:\Gamma\to\mathrm{GL}_r(K_\infty)\) be a finite central cover for a number field \(K\). Take \(U\) to be the inverse image of the maximal compact subgroup of `infiniteAdelicGLRealReductive K r`. The statement asserts that \(U\) is compact and maximal among compact subgroups.

Assume also that \(\Gamma\) is Hausdorff and second countable with its Borel measurable structure. Fix a Haar measure \(\mu\) and any Lie group atlas modelled on a finite-dimensional real normed space. For every irreducible unitary Hilbert representation \(\pi\) admissible at \(U\), there is a locally integrable complex function \(\Theta\) such that every smooth compactly supported test \(b\) gives a trace-class operator with
\[
  \operatorname{tr}\pi(b)=\int_\Gamma b(x)\Theta(x)\,d\mu(x).
\]
The same measure enters the integrated action and the character integral.

This is a specialization of `HarishChandraRegularCharacterStatement`. The intended deduction uses the full matrix algebra to establish inner type and the lifted Lie group structure to apply the character theorem. The local matrix coordinates supplied by the covering projection let one transfer tests from the given atlas to that structure. Integrability against smooth bump functions then gives the stated local integrability. This formulation allows one to test convergence against a character by an ordinary dominated convergence argument.
