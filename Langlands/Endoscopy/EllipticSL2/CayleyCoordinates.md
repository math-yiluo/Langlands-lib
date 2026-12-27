# The Cayley chart and scalar extension

`Cayley.point` is the Hilbert image of the unit $1+x\eta$ in the quadratic algebra $\eta^2=d$ over a field $F$. It requires only $1-dx^2\ne0$. This permits the same chart after scalar extension to a splitting field. `den_ne` proves the condition automatically when $d$ is nonsquare, since a zero would give $d=(x^{-1})^2$.

The construction extends the curve `cayley` of `TorusExtension` to fields without a chosen norm. Its two coordinates `coords` satisfy

$$\operatorname{formula}(d,x)=\left(\frac{1+dx^2}{1-dx^2},\frac{2x}{1-dx^2}\right).$$

Indeed the Hilbert image times the conjugate of $1+x\eta$ equals $1+x\eta$. Multiply by $1+x\eta$ and take coordinates to obtain `coords_point`. Applying a field homomorphism to this expression proves `map_point` for `mapTorus`. In a topological field `continuousAt_formula` gives continuity at each parameter where the denominator is nonzero.

In characteristic zero `im_point` detects regularity by $x\ne0$. Conversely assume $d\ne0$ and take a point $(a,b)$ of norm one with $b\ne0$. Since

$$db^2=(a-1)(1+a)\ne0,$$

the parameter $x=b/(1+a)$ is defined. Then $dx^2=(a-1)/(1+a)$, so $1-dx^2=2/(1+a)\ne0$. Substitution recovers both coordinates in `inverse`, and `point_param` follows by injectivity.

For a nontrivially normed field and nonsquare $d$, `point_eq_cayley` follows by coordinates. In characteristic zero the range of `cayley` therefore contains the regular locus. Applying `dense_regular` gives `denseRange_cayley`.
