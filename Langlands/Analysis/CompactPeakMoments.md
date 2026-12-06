# Polynomial moments on a compact maximum locus

Let \(X\) be compact Hausdorff with a finite Borel measure positive on nonempty open sets. Let \(h:X\to[0,1]\) and \(g:X\to\mathbb R\) be continuous. If \(h(x_0)=1\), \(g\) is constant on \(\{h=1\}\), and \(\int h^n g=0\) for every nonnegative integer \(n\), then `eq_zero_of_peak_moments` gives \(g(x_0)=0\). `complex_eq_zero_of_peak_moments` gives the complex-valued version by applying the real result to both components.

The proof uses Weierstrass approximation on \([0,1]\) to replace powers of \(h\) by arbitrary continuous functions of \(h\). If \(g(x_0)\ne0\), the function \(G=g(x_0)g\) is positive on the maximum locus. The compact set \(\{G\le0\}\), if nonempty, has maximum height \(b<1\). The test \(t\mapsto\max(t-b,0)\) then gives a nonnegative integrand that is positive at \(x_0\), contradicting the vanishing integral.
