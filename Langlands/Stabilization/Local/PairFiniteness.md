# Torus coordinates for matching endoscopic pairs

`PairFiniteness.Statement` relates the endoscopic fibre `XE` to the
two-term parameters of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.5, pp. 1234–1236, in particular (1).
The separation assertion uses the argument of X.7.6, pp. 1236–1237.
This formulation makes the input from endoscopic duality explicit.

Fix a strongly regular point $g$ over the number field $F$. Use
`EllipticCharts` to choose a family of inequivalent elliptic data for
the twisted matrix L-group. The fibre `XE A g` consists of stable
classes matching $g$ modulo outer automorphisms, with the datum
retained. See vol. 1, I.1.5 and I.4.9, and `EndoscopicFibre`.
The assertion applies to any such family, including subfamilies.

## Dual and geometric coordinates

A `Frame` fixes an embedding $e$ of the dual torus in the ambient dual
group, taking the dual centre into its matrix centre. The twist matrix
$\tau$ acts on this torus by $\widehat\theta$. Lifts $(l_w,w)$ of Weil
elements in the ambient L-group act by the prescribed Galois action
through $\Gamma=\operatorname{Gal}(E/F)$.

A `Marking` chooses a representative point of each pair and a matrix
$k$ identifying dual torus coordinates. For two pairs over the same
datum, if an automorphism $z$ of that datum satisfies
$k_2 z k_1^{-1}\in e(\widehat T)$, its outer action must carry the
first chosen point to the geometric class of the second. This is the
compatibility of the geometric matches with identification of the
dual torus maps. It is imposed only on automorphisms of a single datum.

Assign each pair a parameter `P` from `SplittingFiniteness`. For every
pair the hypothesis `Aligned` must hold for some representative
$(f,b)$ of its parameter. For the endoscopic element $\widetilde s$
and subgroup $\mathcal M'$ this means $k$ belongs to the ambient dual
group and

$$
 k\widetilde s k^{-1}\in Z(\widehat M)e(s)\tau,\qquad
 (k^{-1}e(t)^{-1} l_w k,w)\in\mathcal M'
$$

for every lift $s$ of $b$ modulo the centre and every lift $t$ of
$f(w)$ modulo the connected fixed torus. The inverse on $e(t)$
corresponds to the convention $w(b)=b\,d(f(w))$ of `WeilLocalization`.
These are conditions on matrix representatives before passing to
cohomology.

## Conclusions and scope

* The assignment `P` is injective.
* For a finite order twist and an elliptic torus in the lattice sense of
  `EllipticFiniteness`, the fibre is finite provided the parameters
  satisfy `SplittingFiniteness.bounded` with a common twisting character
  and finite set of finite places.
* At a finite place with a single place above it in $E$, localization of
  the parameter together with its restriction character distinguishes
  the pairs. Two distinct pairs with equal localized parameters have
  different sharp values on a local idèle at a place of $E$ outside
  the places above any prescribed finite set of finite places of $F$.

For the application to the full family of X.7.5 the endoscopy of
vol. 1, I.1 and I.4 must supply compatible torus coordinates and the
geometric realizations for the relevant data. The comparison with
the automorphic character of the sharp group in I.2.7 must identify
the sharp values and give the ramification condition. The statement
assumes the coordinates and states the separation in terms of their
localizations and sharp values. It does not assert the existence of a
globalization or of these comparisons for an arbitrary family.
