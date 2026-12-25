# Cancelling the common target discriminant

`rawMatching` proves `RawMatchingStatement`. Fix a row $y$ of `D.rows` with $|D^H(y)|^{1/2}\neq 0$, a transversal $X=(x_i)$ of the source fibre and a transversal $Y=(y_j)$ of the stable class of $y$, all of whose points are regular, and assume $|D^H(y_j)|^{1/2}=|D^H(y)|^{1/2}$ for every $j$. Here $|D(\cdot)|^{1/2}$ is `lieDiscriminantFactor` and $O(\cdot)$ is `rawOrbital`.

Since $|D^H(y)|^{1/2}\neq 0$, it suffices to prove the identity after multiplying both sides by $|D^H(y)|^{1/2}$ (`mul_left_cancel₀`), and this factor distributes over both finite sums.

- On the source, the factor cancels the denominator of `rawFactor`:
  \[
    |D^H(y)|^{1/2}\,\Delta(y,x_i)\,\frac{|D^G(x_i)|^{1/2}}{|D^H(y)|^{1/2}}\,O(x_i)
    = \Delta(y,x_i)\,|D^G(x_i)|^{1/2}\,O(x_i),
  \]
  which is $\Delta(y,x_i)\,J^G(x_i,f)$ by the definition of `Kernel.J` at the regular point $x_i$.
- On the target, the assumed equality of discriminant factors gives
  $|D^H(y)|^{1/2}\,O(y_j)=|D^H(y_j)|^{1/2}\,O(y_j)=J^H(y_j,h)$, again by the definition of `Kernel.J` at the regular point $y_j$.

The two resulting sums are equal by the third component of `OrdinaryMatches` at $y$, applied to $X$ and $Y$. That component holds for every pair of transversals, so the argument does not use nonemptiness of $X$. For an empty source transversal it gives vanishing of the target sum.
