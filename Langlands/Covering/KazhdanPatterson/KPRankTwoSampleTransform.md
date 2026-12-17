# Square bounds for transforms with compactly supported kernels

Given a family $v_i$ satisfying `LocalBessel` and a jointly continuous kernel $k(z,x)$, entire in $z$ and supported in a fixed compact $C$ in the second variable, `LocalBessel.sample` gives `SquareLocal` for the real restrictions of
$$
 a_i(z)=\int k(z,x)v_i(x)\,d\mu(x).
$$
The measure is finite on compact sets. For entireness, `differentiable_sampleTransform` restricts the measure to $C$ and applies `differentiableOn_integral_of_bounded` in one complex coordinate. Uniform bounds on compact parameter sets follow from joint continuity on products of compact sets and vanishing off $C$.

Fix $|z|=2$, a finite set $s$ and put $E=\sum_{i\in s}|a_i(z)|^2$. Write $u=\sum_{i\in s}\overline{a_i(z)}v_i$. Then $\int_C k(z,x)u(x)\,d\mu(x)=E$ and $\int_C |u|^2\,d\mu\le BE$ by the local square bound. Take $D=B+1$ and a bound $L$ for $|k|$ on the circle times $C$. The elementary inequality $2D|ku|\le (DL)^2+|u|^2$ gives
$$
 2DE \le \mu(C)(DL)^2 + BE.
$$
Thus $E\le \mu(C)(DL)^2$ independently of $s$ and $z$. Applying `SquareLocal.of_circle` supplies the common square summable majorants at zero and for the difference quotients.
