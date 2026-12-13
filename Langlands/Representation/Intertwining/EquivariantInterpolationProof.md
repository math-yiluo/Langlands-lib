# Extending by weighted conjugation

`equivariantInterpolation` proves `EquivariantInterpolation`. The proof is a finite averaging argument for the extension step motivated by Silberger, *Introduction to Harmonic Analysis on Reductive p-adic Groups* (1979), §5.5.3, pp. 348–349.

For each $w$ choose a denominator $d_w$ for $A(w,-)$ in the separating algebra $R$. At the point $y$ put

$$D_w(y)=d_{w^{-1}}(y)d_w(w^{-1}y).$$

The algebra is stable under the group action, so these factors belong to $R$. They have no zeros. In `selector`, for each $w$ moving $x_0$, take a separating function and subtract its value at $wx_0$. For elements fixing $x_0$ use the constant one. The product of these functions and all the $D_w$ is nonzero at $x_0$ and zero elsewhere on its orbit. Scale by the inverse of its value at $x_0$ times the inverse stabilizer order to get a function $p$ with $\sum_w p(wx_0)=1$. Characteristic zero ensures that this normalization exists. Omitting the factor $D_w$ from the product shows that $p=q_wD_w$ with $q_w\in R$.

Define

$$E(x)=\sum_w p(wx) A(w^{-1},wx) L A(w,x).$$

At $x_0$ only stabilizer elements contribute, and all their conjugates of $L$ equal $L$. Right multiplication of the summation index by $v$ and the cocycle identity give $E(vx) A(v,x)=A(v,x)E(x)$. Finally `entries_mul` expands a matrix entry of a product in a finite basis. The two denominators needed in each summand multiply to $D_w(wx)$, already supplied by $p(wx)$. The remaining factor $q_w(wx)$ belongs to $R$, so every entry of $E$ does as well.
