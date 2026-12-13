# Quadratic dilation estimate on open cones

`Langlands.Analysis.quadraticDilationEstimate` proves `QuadraticDilationEstimateStatement` in `Langlands.Analysis.DilationDifference`. The proof works with any additive Haar measure on the given finite-dimensional real normed space. The amplitude may jump across the null complement of the open cone.

Write $d=\dim E$, $Q(x)=B(x,x)$, $P(x)=B(Jx,x)$, $W=(1+P)^{-1}$ and $Xf(x)=Df(x)[Jx]$. Introduce a smooth weight $w$ in the integral and write
$$
I_w(a,s)=\int e^{iQ(x)}w(x)a(sx)\,d\mu(x),\qquad
V_w(a,t)=D_n(s\mapsto s^{-n}I_w(a,s))(t).
$$
The auxiliary estimate is uniform for $t>0$. Suppose $w$ has order $k$ in the sense of `QuadraticDilationWeights`, so that each $X$ derivative, including order zero, grows at most like $(1+\|x\|)^k$. If $k+n-2m<-d$, then $|V_w(a,t)|\le C\varepsilon$ for amplitudes supported in the closed ball of radius $R$ with derivatives of orders zero through $n+m$ bounded by $\varepsilon$ on $S$. The constant is chosen before $a,\varepsilon,t$.

For $m=0$, move the difference into the integral. The lemma `diff_integral` checks integrability and linearity at each halving. On the conull cone every positive ray stays in the cone, and `difference_bound` in `QuadraticDilationBounds` gives the pointwise bound $\|x\|^n\varepsilon$ for the differenced amplitude. The phase has modulus one. Mathlib's `integrable_one_add_norm` applies to the resulting majorant $A(1+\|x\|)^{k+n}\varepsilon$.

For the induction step put $z=wW$ and $c=(d/dv)_{v=0}\det(1+vJ)^{-1}$. Apply `weighted_parts` in `QuadraticDilationParts` to the weight $e^{iQ}z$. Using $Pz=w-z$ yields
$$
2i I_w(a,s)=(c+2i)I_z(a,s)-I_{Xz}(a,s)-I_z(Xa,s).
$$
This argument uses the independent dilation hypothesis to justify differentiation under the integral on $S$. The identity holds at every positive scale. Linearity gives the same formula for $V$ in `diff_parts`. Both $z$ and $Xz$ have order $k-2$ by `symbol_W`. The amplitude $Xa$ has the same support bound and `bound_X` controls its derivatives at the cost of one derivative of $a$. Apply induction to the three terms and divide the triangle inequality by two.

Finally $w=1$ has order zero. Taking $m=\lfloor(d+n)/2\rfloor+1$ gives $n-2m<-d$. Thus $N=n+m$ suffices for the stated estimate on $0<t\le1$.
