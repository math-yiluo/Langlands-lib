# Imaginary twists and the chamber sum

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.3, proof of (ii) on printed p. 941 (PDF p. 381), changes
the imaginary variable in (1). VIII.1.4, proof of (5) on printed p. 943
(PDF p. 383), uses twist eigenvalues to detect support in a height fibre.
The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Splitting and translation

Fix an origin for the affine lattice. In `Spectral.translate`, an
imaginary class $\mu$ acts on a torus parameter $z$ by adding $i\mu$
to a logarithm of $z$. Its value at $x$ is therefore
$z(x)\exp(i\mu(x))$, independent of the two representatives.
`Spectral.twist` precomposes a function on the affine torus with this
translation, retaining the scalar coordinate. This realizes the splitting
used on p. 941.

## Statement

`ChamberTranslationStatement` concerns a function $\varphi$ on the
affine torus and probability Haar measure on the imaginary torus. Write
$A_{x,P}(\varphi)$ for `summand` with fixed weights and shifts. Twisting
multiplies $A_{x,P}$ by $\exp(i\mu(x))$. Also, if the twist by a particular
$\mu$ acts on $\varphi$ by a scalar $c$, it acts by $c$ on the chamber
sum. One can take $c$ equal to the value of the twisting character at
the ambient height $Y$ in the argument of VIII.1.4(5).

For a full lattice, a finite arrangement closed under negation, a
partition by chamber weights, and shifts satisfying `DeepShift` in
chosen chamber directions for a list of coroot factors clearing the
denominator at some height, there is a finite set $S$ independent of
$\mu$. All the twisted summands vanish for $x\notin S$, and the sum is

$$
\sum_{x\in S} \exp(i\mu(x))\sum_P A_{x,P}(\varphi).
$$

This gives the polynomial dependence in the imaginary variable. The
statement does not assert finiteness of elliptic representation families,
the Paley–Wiener isomorphism, or the orbital support theorem.
