# The common tangent and the root system of the norm-one Levi

Let $\mathfrak h$ be a theta-stable Cartan with a real root $\alpha$ and
root triple. Assume its inverse Cayley transform $\mathfrak t$ is compact.
Let $Q$ have split part equal to the split part of $\mathfrak h$, and
write $\mathfrak b$ for the compact Cartan of its norm-one Levi from
`CartanLevi`. The map `wallLeviCartanEquiv` identifies $\mathfrak b$
with $Z=\ker\alpha$ inside $\mathfrak h$. The inclusion takes values
there because real roots vanish on compact vectors. It is injective by
the left inverse in `CartanLeviRoots`, and surjective because every
vector of $Z$ lies in $\mathfrak t$ and is therefore compact.

Write $T$ for the inclusion of $Z$ in $\mathfrak t$, $N$ for the compact
normal and $H$ for the split coroot. The pullback `splitWallParameter`
of a form $\gamma$ takes the value $\gamma(Tz)$ on $z$ and
$-i\gamma(N)$ on $H$. These identities follow from the action of the
complex Cayley transform on the two summands. The map `wallLeviForm`
restricts the pullback to $\mathfrak b$.

`wallLeviForm_bijOn` gives a bijection from the roots on $\mathfrak t$
vanishing on $N$ to all the roots on $\mathfrak b$ of the norm-one Levi.
Here is the argument implemented in Lean.

* A complex Lie automorphism mapping one complexified Cartan to another
  pulls roots back to roots. To check this, extend the root space equation
  by complex linearity and pull a nonzero root vector back by the inverse
  automorphism. Surjectivity on the complex Cartan ensures the form is nonzero.
* Apply this to both directions of the complex Cayley transform. A pulled
  back root is imaginary precisely when it vanishes on $H$, as it takes
  real values on $H$ and imaginary values on $Z$. This is equivalent to
  $\gamma(N)=0$.
* `isCartanRoot_restriction` and `isImaginaryCartanRoot_extension` in
  `CartanLeviRoots` identify those imaginary roots with the Levi roots.
  Finally, two forms vanishing on $N$ that agree on $T(Z)$ agree on all
  of $\mathfrak t$ by `compactWallChart`.
