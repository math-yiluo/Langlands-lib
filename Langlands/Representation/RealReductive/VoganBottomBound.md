# Removing the central scalar in the compact Levi grading bound

Let $Z$ be the character grading point and $j$ the compact Levi inclusion. For root geometry $h$, `h.bottomValue` is the sum of `leviScalar` and the transfer trace at a lift of $Z$. The value is independent of the lift by injectivity. Every such lift is an imaginary compact direction central in the Levi. Indeed the imaginary coefficient recovers a real lift, and the Levi range is the kernel of $\operatorname{ad}Z$. The formula `bottom_scalar` now follows from `central_imaginary` of `VoganBottomCentral`.

For `bottom_bound` take any compact Levi direction $Y$ whose image is imaginary compact. Write $Y=i y$ with $y$ real compact. Split $y$ into central and derived parts, projecting both to the compact algebra by averaging with the Cartan involution. The involution preserves the center and derived algebra, so this gives a central compact $C$ with $Y-iC$ in the complex derived algebra.

The adjoint eigenbases and eigenvalues on both Levi Lie algebras are unchanged by subtracting $iC$. On the fine label the subtracted operator is scalar with value `leviScalar` at $Y$, since this functional equals the action on $iC$ and vanishes on the derived algebra. Applying `meetsGradingBound` to the difference gives
$$
\operatorname{Re}(a-\mathrm{leviScalar}(Y))\le \tfrac12\sum_j\max(f_j,0)-\sum_i\max(d_i,0)
$$
for each eigenvalue $a$ on the label. Here $f$ and $d$ are respectively the real adjoint degrees on the complex Levi and its complexified compact Lie algebra.
