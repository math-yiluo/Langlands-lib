# Integrality of a motion after two torus shifts

Let $C$ be a chart and let $M$ be an [origin model](FacetOriginModel.md)
for it with split chart $S$. Write $K=F^{\mathrm{sep}}$. Suppose $v,w$ have
tame denominators on the full character lattice $X$, and choose torus
points $a,b$ over $K$ satisfying

$$
\chi(a)=\varpi^{v(\chi)},\qquad \chi(b)=\varpi^{w(\chi)}
\qquad (\chi\in X)
$$

using the coherent powers of the tame frame. We identify the torus points
with their images in the chart when forming products in $G(K)$. For
$g\in G(F)$ put $s=bga^{-1}$.

* `Chart.OriginModel.shifted_integral` assumes $C$ realizes a transport
  $t$ and $d=w-v$ is invariant under all the weight maps of $t$. If $g$
  [carries](FacetMotion.md) $v$ to $w$, then $s$ is integral in $M$.
* `Chart.OriginModel.carries_of_shifted_integral` shows that if $s$ is
  integral then $g$ carries $v$ to $w$. This implication uses just the
  prescribed shifts and integrality.

These are internal criteria for constructing the
[reduction of a motion](FacetShiftedMotion.md). They extend the
[shifted fixer calculation](FacetOriginFixerIntegral.md) to distinct
positions, with the central displacement specified on the whole lattice.
They apply to any rational group element, including torus normalizers.

## Proof

Write $\nu$ for the extension of the normalized additive valuation of $F$.
For every $F$-character $\lambda$ let $\xi$ be its restriction to the pinned
torus, in the coordinates of $X$. The [character restriction
formula](FacetCharacter.md) and base change of character evaluation give

$$
\nu(\lambda_K(s))=w(\xi)-H(g)(\lambda)-v(\xi),
$$

where $H$ is `valuationHeight`, the negative order. Thus the height
condition says precisely that these orders vanish. If $s$ is integral,
its inverse is integral too, so both signs of every character order are
nonnegative. This gives the height condition. Using the reduction of $s$
in `Chart.ReducesMotion.carries` supplies the bounds at every depth.

For the forward implication, $M$ also requires integrality of characters
defined over $K$. First `Chart.ShiftedIntegral.exists_rational_power`
produces $n>0$ and $r\in G(F)$ such that $r=(ba^{-1})^n$. Indeed,
[clearing denominators](FacetSpecialTameProof.md) makes $nd$ integral.
The character values of $(ba^{-1})^n$ are then fixed by Galois, since the
chosen root of each denominator raised to that denominator is the base
uniformizer. Invariance of $d$ makes these values unchanged by transport
of the character as well. The torus action in `Chart.Realizes`, separation
by split torus characters, and [descent of geometric
points](FacetOriginFibre.md) now give $r$.

For any $K$-character $\psi$ one has
$\psi(rg^n)=\psi(s)^n$ by commutativity of its target. In particular all
$F$-characters have order zero on the rational point $rg^n$. To handle
$\psi$, use [finite Galois descent of character evaluations](../../GroupScheme/Rational/AffineCharacterFiniteGaloisDescent.md)
to choose a finite Galois extension $L/F$ and a character over $L$ giving
its values on rational points. The [norm character](../../Representation/Plancherel/TorusNormKernel/NormCharacter.md)
is defined over $F$, and the order of its value is $[L:F]$ times the
order of the original value by the [finite extension valuation
formula](../../LocalField/FiniteGaloisExtensionValuation.md). Hence the
order of $\psi(rg^n)$ vanishes, and so does the order of $\psi(s)$.

Finally the shifts carry the split bounds at $v$ and $w$ to the bounds at
zero. The depth-zero carrying identity therefore says that the adjoint
action of $s$ preserves the origin lattice in both directions. Together
with the character calculation this is the integral-point criterion of $M$.
