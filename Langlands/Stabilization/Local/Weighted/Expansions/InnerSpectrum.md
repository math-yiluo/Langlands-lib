# Spectral restriction for the inner fibre

`InnerSpectrumStatement` combines the auxiliary extension of
Mœglin–Waldspurger, vol. 1, III.2.3, printed p. 325, with the character
restriction in III.2.4, formula (2) and the tempered assertion on p. 328.
It uses integrated distribution characters in the chart of a rational
base point.

Let $p$ be prime, $F$ a finite extension of $\mathbf Q_p$, $G$ quasi-split
over $F$, and $m:G\to A$ an adjoint quotient. For any $a\in A(F)$
write $\theta$ for its inner action on $G(F)$. Then there are a quasi-split
$H$, a torus $D$, a closed normal inclusion $i:G\to H$ and an fppf
quotient $q:H\to D$ by its image. There are $d\in D(F)$ and a scheme
map $j:G\to H$ giving the pullback over $d$, with

$$j(gx\theta_{a_T}(y))=i(g)j(x)i(y)$$

on every test scheme $T$ over $F$. Here $a_T$ is pulled back along the
unique map to the terminal test scheme of $F$. The map $q$ is onto on
rational points and each $u\in D(F)$ equals $q(z)d^n$ for some
$z\in Z(H)(F)$ and $n\in\mathbf Z$.

For this same $i$ and $t=j(1)$, `FibreCharacterImage` asserts the following.
The canonical affine point topologies make $G(F)$ and $H(F)$ Hausdorff,
locally compact, second countable, totally disconnected topological groups,
with $H(F)$ nonarchimedean. Use Borel structures on these groups and their
quotients by their abstract centres. Take arbitrary Haar measures $dg,dh$
on the groups. Fix the same arbitrary universe of complex representation
spaces on both sides.

* If $\rho$ is an irreducible admissible representation of $H(F)$, then
  $\rho\circ i$ is admissible and is irreducible whenever the restricted
  distribution below is nonzero.
* There is a unique complex-linear map $L$ on the span of irreducible
  admissible characters of $H(F)$ with the following properties. On each
  such character integrated against $dh$, it gives the distribution
  $$L(\Theta_{\rho,dh})(f)=
  \operatorname{tr}\big((\rho\circ i)(f\,dg)\rho(t)\big).$$
  This is the finite-rank trace on Schwartz–Bruhat tests in the left
  chart $j(g)=i(g)t$. Its range is exactly the span of
  $f\mapsto\operatorname{tr}(\pi(f\,dg)U)$ for irreducible admissible
  $\pi$ of $G(F)$ and invertible $U$ with $U\pi(g)=\pi(\theta(g))U$.
  For any Haar measures on the central quotients, $L$ carries the tempered
  span onto the corresponding twisted tempered span.

Temperedness here uses `IsTemperedModCenter` on the underlying action,
with smooth unitary central character and absolute smooth matrix
coefficients in $L^{2+\epsilon}$ modulo the centre for every $\epsilon>0$.
The formula retains $\rho(t)$ itself without changing its scalar.
