# The determinant and coordinate at a single root wall

`Langlands.RealReductive.CartanWallSwitchStatement R` is an internal calculation in a root frame $B$ of a θ-stable Cartan. Take the root triple $(H,E,F)$ at index $i$, so $E=B_i$. For a functional $f$ on the labels, `positive` is the span of the basis vectors of strictly positive $f$-weight and `positiveMinor` is the corresponding principal minor $Q_f$. The predicate `Crosses` on $f,d,g$ says that $d$ vanishes on the chosen root and the strictly positive indices for $f$ and $g$ consist of the strictly $d$-positive indices together with the chosen index and the opposite root index, respectively.

Suppose a complex-linear bracket endomorphism $T$ fixes the complex Cartan modulo the strictly $f$-positive space. Write $[X]_i$ for coordinate $i$ and put

$$s=-[TH-H]_i/2,\qquad z=[TE]_i.$$

`RootTriple.SwitchLaws` asserts that $z\ne0$, that $T$ preserves the strictly $d$-positive space and that

$$-[T[X,H]]_i/2=z[X]_i$$

for $X$ in the strictly $f$-positive space. This last formula computes the linear variation of the parameter along the endomorphism $T\operatorname{ad} X$.

Write $x(t)=\exp(t\operatorname{ad} E)$ and $w=x(-1)\exp(\operatorname{ad} F)x(-1)$. Choose the multiplier $M=x(-s)$ and $m=1$, or, if $s\ne0$, $M=x(1/s)w$ and $m=s^2$. The new operator $U=MT$ preserves brackets and fixes the complex Cartan modulo the strictly $g$-positive space. The determinant identity is

$$Q_g(U)z^2=mQ_f(T).$$

It compares the two positive subspaces through their common wall subspace and the two root lines of the triple.
