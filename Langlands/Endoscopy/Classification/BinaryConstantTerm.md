# Two triangular regions in the normalized constant term

This calculation uses `BaseChange.normalizedParabolicConstantTerm_apply` with the upper Borel, the integral maximal compact $K$ of mass one, and radical measure giving $N\cap K$ mass one. The singleton blocks identify each element of the Levi with $m=\operatorname{diag}(a,b)$. The block modulus product reduces to the one pair of indices, giving $\delta(m)=|a/b|$. The proof identifies each radical element with $n(w)=\left(\begin{smallmatrix}1&w\\0&1\end{smallmatrix}\right)$ and membership in $N\cap K$ with $v(w)\le1$ for the multiplicative valuation $v$.

For a compact-conjugation invariant test with `TriangularValues P z`, the inner compact integral is just $f(mn)$. There are two possibilities for a nonzero value.

* If $b$ is a unit and $a/b\in P$, write $mn=(mnm^{-1})m$. For $mnm^{-1}=n(w)$ the upper right entry of the product is $wb$. Hence the integrand is $z$ times the indicator of $N\cap K$ evaluated at $mnm^{-1}$. The pushforward of radical Haar by this conjugation is $\delta(m)^{-1}$ times radical Haar by `AllField.glBlockModulusHaar`. Integrating and including the positive half modulus gives $\delta(m)^{-1/2}z$.
* If $a$ is a unit and $b/a\in P$, the upper right entry of $mn(w)$ is $aw$. The radical integral is $z$, giving $\delta(m)^{1/2}z$ after normalization.

For `SmallShell P t` the two cases are disjoint. In each case the result is $\mathrm{factor}(t)z$ by the small-coordinate factor formula. In all other cases the radical integrand vanishes. This gives `constantTerm_eq` without an assumption on the inducing character.
