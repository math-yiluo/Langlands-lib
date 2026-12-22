# The two exponential products in a compact diagram

`DiagramExponentialProductStatement` connects the compact factorization in
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1 p. 147,
with the inverse isogeny on Lie algebras of §5.3 p. 151 and the element
used in the formula for $\varphi$ in §5.4 p. 152. It states a derived
existence result for the geometric comparison before choosing rational
classes on the twisted side. This file does not prove the result.

Fix an unramified diagram at $\epsilon$, aligned pinned groups and a
comparison differential. Suppose $\gamma=u_0\epsilon$ and take a
`DiagramCompactTorus` for $(\gamma,u_0)$. This includes a rational lift of
$u_0$ to the torus, its topological unipotence and the exponential bound
on that torus. The conclusion gives a `DiagramExponentialProduct`.

* In the pinned model of the connected centralizer of $\epsilon$ there
  is a rational topologically nilpotent $Y$ with exponential $u$ mapping
  to $u_0$. Geometric conjugation by $r$ puts $Y$ in the diagram torus
  with simply connected and central coordinates $(x,y)$.
* Write $W$ for the neutral fixed torus, $w$ for its inclusion in the
  original torus, $\pi$ for the projection to the endoscopic torus and
  $e$ for the coordinate of $\epsilon$. There is $a_0\in W(\bar F)$
  such that $c=\pi(w(a_0))e$ represents $\gamma$ after the same conjugation
  by $r$. For all characters $\chi$ one has
  $\chi(c)=\chi(e) f(d\chi(Y_{x,y}))$, where $Y_{x,y}$ denotes the source
  toral coordinate. The only requirement on $f$ away from those arguments
  is $f(0)=1$.
* The image of $w(a_0)$ in the original group lies in the connected
  centralizer of $\eta$ and forms a `DiagramExpPair` with `targetVector`,
  obtained using $d(\pi\circ w)^{-1}$. Left translation of $\eta$ by
  this point satisfies the geometric matching equation for $\gamma$.

The construction combines `DiagramIsogenyExpStatement` on the two maximal
tori of the endoscopic centralizer with the coordinate identities of
`Differential`. The norm inverse supplies the prime-to-residue-characteristic
denominator. The conjugator centralizes $\epsilon$, so only the unipotent
factor changes in the product. Functoriality of the geometric exponential
and the square defining the neutral fixed torus give the ambient exponential
and its centralizer membership. The projection equation is precisely the
lift condition in `DiagramGeometricClassStatement`. The result leaves the
rationality of the twisted product open.
