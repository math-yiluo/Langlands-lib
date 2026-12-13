# Dilation differences along rays

The estimates here address the factor $s^{-n}$ in `QuadraticDilationEstimateStatement` and the linear vector field used to differentiate the phase. Write $D_m$ for `dilationDifference m`. For $t>0$ define
$$
F_{m,k}(f,t)=t^kD_m(s\mapsto s^{-k}f(s))(t).
$$
The recursion gives
$$
F_{m+1,k}(f,t)=\frac{2^{m+1} F_{m,k}(f,t)-2^k F_{m,k}(f,t/2)}{2^{m+1}-1}.
$$
By induction, differentiation of $F_{m,k+1}(f,t)$ gives $F_{m,k}(f',t)$. The chain rule for halving supplies the missing factor $1/2$.

Suppose $s x\in S$ for every $s>0$ and $a$ is smooth on the open set $S$, with its Fréchet derivatives of orders zero through $n$ bounded by $\varepsilon$ there. For $f(s)=a(sx)$, `scaled_bound` proves
$$
|F_{n,n}(f,t)|\le t^n\|x\|^n\varepsilon.
$$
The zero case is the bound for $a$. In the step from $n$ to $n+1$, the two coefficients in the numerator coincide. Apply the mean value bound to $F_{n,n+1}$ on $[t/2,t]$. Its derivative is controlled by induction applied to $y\mapsto Da(y)[x]$, whose derivatives through order $n$ are bounded by $\|x\|\varepsilon$. The interval length is $t/2$ and $2^{n+1}/(2^{n+1}-1)\le 2$. Dividing by $t^n$ gives `difference_bound`. This proof uses only strictly positive scales.

For $Xa(y)=Da(y)[Jy]$, `bound_X` bounds derivatives through order $N$ by a constant times the bound for $a$ through order $N+1$, assuming $a$ vanishes for $\|y\|>R$. Outside the closed ball $Xa$ vanishes locally. Inside it, the higher product rule for evaluation of continuous linear maps gives a sum involving derivatives of $Da$ and $J$. Openness identifies the derivatives within $S$ with the ordinary derivatives. The finitely many coefficient sums for $J$ have a common bound on the compact ball. The resulting constant is independent of $a$.
