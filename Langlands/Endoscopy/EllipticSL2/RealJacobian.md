# Changing logarithmic height to a sheet coordinate

For $d<0$ and $z=(a,b)$ with $b\ne0$, put $x=bA$, $c=x^2-db^2>0$ and $y=b\exp(t)$. The matrix of determinant $a^2-db^2$ with first row $(a+x,y)$ and trace $2a$ has lower left entry $-c/y$. Thus the coordinates of `RealSheets` are
$$
v=\frac{y-c/y}{2},\qquad w=\frac{y+c/y}{2}.
$$
This substitution, derived from the matrix model in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.2.1), relates plane measure to the two sheets in the orbital difference of (2.5.1).

For $\varepsilon^2=1$ and $\varepsilon b>0$, `wCoord_eq` gives $w=\varepsilon\sqrt{v^2+c}$. The identity $y=v+w$ gives injectivity of $t\mapsto v$ as well as an inverse $\log((v+\varepsilon\sqrt{v^2+c})/b)$ with positive logarithm argument. The derivative of $v$ is $w$, possibly negative. Its absolute value cancels the weight $1/\sqrt{v^2+c}$ in the one-dimensional change of variables `integral_height`.

`planeTest` evaluates a test $f((a,w),(x,v))$ in $(A,t)$ coordinates. For a continuous compactly supported test with integrable `planeTest`, `integral_planeTest` applies Fubini, the height substitution and the rescaling $x=bA$. The result is $|b|^{-1}$ times the integral of `sheet d ε f z` on the $(x,v)$ plane. This calculation retains the two orientations of the height substitution.
