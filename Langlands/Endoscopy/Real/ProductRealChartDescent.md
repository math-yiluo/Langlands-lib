# Descent of signed elliptic plane charts

Let $E$ be the complexification of a signed real plane chart with signs $s$. A complex orthogonal transformation $g$ has [toral cocycle](RealEllipticStableStatement.md) $a$ if

$$
\overline{g x}=g E(a)\overline{x}
$$

for all vectors $x$, writing $E(a)$ for the rotation in this chart. The result `ComplexChart.hasCocycle_sign_iff` identifies transformations with cocycle $r/s$ (embedded as signs) exactly with transitions from $E$ to complexifications of real charts of signs $r$.

For the construction, take $D=E.\mathrm{coord}\circ g^{-1}$. The cocycle formula and `descent_relative` show that $D$ carries conjugation to the signed swap with signs $r$. On real vectors, `firstCoordinates D` retains just the first coordinate of each isotropic pair. The second coordinate is the sign times the conjugate of the first, so the real linear map is injective. The original chart gives the dimension equality needed for surjectivity. Expanding the cross pairing on such pairs gives the signed real pairing, since $z+\bar z=2\operatorname{Re} z$. This constructs the real chart together with its complexification $D$. The reverse implication follows from `transition_cocycle`.

`ComplexChart.HasCocycle.transition` allows any toral cocycle and a rotation on the right of $g$. Applying conjugation twice gives $a\sigma(a)=1$ with $\sigma(a)=\bar a^{-1}$, so each coordinate of $a$ is real. Choose complex square roots $u_i^2=a_i$. Right multiplication by $E(u)$ changes the cocycle to $a\sigma(u)/u$, whose coordinates $a_i/(u_i\bar u_i)$ square to one. The sign criterion above therefore applies with $r$ equal to $s$ times this sign vector. The argument uses ordinary conjugation on the full set of planes, including the distinguished plane.
