# Open character kernels and powers in the fixed differential kernel

In the nonarchimedean case of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.9, pp. 1252–1253, one chooses a
norm subgroup on which the splitting character is unramified and takes
values in the connected component of the fixed kernel. `FixedPower.Statement`
isolates two properties of the coefficient groups used in this step.

Let \(T\) be the complex dual torus of a based root datum with a based
automorphism \(\theta\). Put \(A=T/T^{\theta,0}\), with the quotient
topology, and let \(d:A\to T/Z(\widehat G)\) be induced by \(1-\theta\).

* Every continuous homomorphism into \(A\) from a nonarchimedean group
  has open kernel.
* Suppose a finite group \(\Gamma\) acts through root datum automorphisms
  commuting with \(\theta\). There exists a positive integer \(n\) such
  that for every \(z\in(\ker d)^\Gamma\) and every \(a\in\mathbb C^\times\)
  of absolute value different from one, there is a continuous homomorphism
  \(\phi:\mathbb C^\times\to A\) with image in \((\ker d)^\Gamma\)
  satisfying \(\phi(a)^n=z^n\).

The second conclusion parametrizes the required powers using a connected
source. In particular, \(z^n\) belongs to the identity component of the
fixed kernel. Taking \(a\) to be the value of an unramified character
at an element of nonzero order allows the same homomorphism to be used
with complex powers of the norm.
