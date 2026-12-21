# Lifting a prime-to-\(p\) point in an unramified diagram

`Langlands.Endoscopy.Weighted.diagramTorsionLift` proves
[`DiagramTorsionLiftStatement`](DiagramTorsionLift.md). Write \(K=F^{\mathrm{sep}}\),
\(p\) for the residue characteristic, \(q\) for the residue cardinality and
\(f:T(K)\to H(K)\) for the given surjection. The proof first solves the
twisted equation for one lift \(\sigma\) of arithmetic Frobenius. It then
uses the reductive model to pass to the whole Galois group.

## Split coordinates and Frobenius

Choose \(\sigma\) by surjectivity of the absolute residue map. For a root
of unity \(x\in K\) killed by a positive integer \(n\) prime to \(p\),
`root_frobenius` proves \(\sigma x=x^q\). Indeed \(n\) is a unit in the
integers of the inertia fixed field, and `mem_inertiaFixedField_of_pow_eq_one`
puts \(x\) in that field. Its valuation is one. By
`Unramified.restrict_arithmetic`, the residues of \(\sigma x\) and \(x^q\)
coincide. Reduction is injective on these \(n\)-th roots of unity by
`fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq`.

In `torus_points`, take a finite Galois splitting field \(E/F\) for \(T\)
and embed it in \(K\). The splitting gives an isomorphism
\(T(K)\simeq (K^\times)^I\) via `CocharacterSplitting.pointsEquiv`.
Since \(F\) has characteristic zero, \(K\) is algebraically closed.
Taking roots coordinate by coordinate proves divisibility of \(T(K)\).
For \(d=|\operatorname{Gal}(E/F)|\), the power \(\sigma^d\) fixes \(E\),
so `CocharacterSplitting.pointsEquiv_naturality` identifies its action
with the coordinatewise field action. Iterating the preceding calculation
gives
\[
  \sigma^d u=u^{q^d}=u^{m+1},\qquad m=q^d-1,
\]
for every prime-to-\(p\) torsion point \(u\). Here \(m>0\) and \(p\nmid m\)
since \(q>1\), \(d>0\) and \(p\mid q\). The calculation allows any finite
Galois splitting field, including a ramified one.

## Two corrections in the kernel

`kernel_root` shows that \(\ker f=(1-\theta)T(K)\) is divisible.
For \(t(\theta t)^{-1}\) take an \(n\)-th root \(w\) of \(t\) and use
\(w(\theta w)^{-1}\). In `lift`, choose \(r>0\) prime to \(p\) with
\(b^r=1\), and take any \(x\) above \(b\). Since \(x^r\in\ker f\), there
is \(t\in\ker f\) with \(t^r=x^r\). Thus \(a=xt^{-1}\) still maps to \(b\)
and satisfies \(a^r=1\).

The defect \(c=z_\sigma a(\sigma a)^{-1}\) is prime-to-\(p\) torsion because
products of such points are killed by the product of their annihilators.
Equivariance of \(f\) and \(\sigma b=f(z_\sigma)b\) give \(f(c)=1\).
In `correct`, take \(y\in\ker f\) with \(y^m=c\). Choose \(s>0\) prime
to \(p\) killing \(c\). Then \(ms\) kills \(y\) and is still prime to \(p\).
Form the twisted product
\[
  v=\prod_{j=0}^{d-1}\sigma^j y.
\]
The kernel is stable under \(\sigma\), and induction on the length shows
that \(ms\) also kills the product. Computing the product of length
\(d+1\) in two ways gives \((\sigma v)y=(\sigma^d y)v=y^{m+1}v\).
Cancelling \(y\) yields \(\sigma v=cv\). Hence \(\rho=av\) is
prime-to-\(p\) torsion, maps to \(b\), and satisfies
\(\sigma\rho=z_\sigma\rho\).

## Integrality and the full Galois equation

The torus is connected reductive and its points commute. Thus
`unramifiedCentralTorsion` applied to \(\rho\) and the given reductive
model \(M\) gives \(\rho\in\texttt{unramifiedUnit}\ M\).
In `extend_equation`, `exists_finite_definedOver` supplies a finite
unramified Galois extension \(L/F\) over which \(\rho\) is defined.
Inertia fixes \(\rho\) and \(z\) is trivial there. Induction using
\(z_{gh}=z_g\,g(z_h)\) gives the equation for all \(\sigma^n i\) with
\(n\ge 0\) and \(i\) in inertia.

For arbitrary \(g\), the elements agreeing with \(g\) on \(L\) and having
cocycle value \(z_g\) form an open neighbourhood of \(g\) by finiteness
of \(L/F\) and local constancy. It contains some \(\sigma^n i\) by
`FrobeniusDegrees.powers_dense`. This element acts on \(\rho\) just as
\(g\) does, proving \(g\rho=z_g\rho\).
