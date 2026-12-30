# Fixed-space inputs for adjacent transport

These internal statements isolate three properties of the standard integral
of `StandardIntertwining` used in `ParabolicTransport`. They concern actual
continued operators before forming the ratios. The integral and the return
product are those in J.-L. Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §1.9 p. 21 and §2.7 p. 39
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
The specific decomposition into implications is internal. This file states
the laws and their sufficiency for the adjacent comparison.

`IsStandardFamily` takes linear parametrizations of the full right
$N$-invariants of two compact pictures at zero. A family agrees on a set
$S$ of unitary parameters with a fraction continuing the weak integral for
some choice of quotient measure. Each point of $S$ must be regular for that
fraction, including invertibility. The definition imposes no condition on
the values of the family outside $S$.

The three laws use one `RationalChambers` system over a nonarchimedean
local field of characteristic zero, a full height lattice, a tempered
finite-length twisted inducing representation, an open level inside the
common compact subgroup, and finite-dimensional coordinates. The charts
can be any entries of the system. The same $S$ is used for all operators
in each law and can be any subset of their common regular locus.

* In `StandardCompositionStatement` the middle chamber $Q$ agrees with
  the two endpoints $P,T$ on every root where those endpoints agree.
  Thus no wall is crossed twice. The law asks for
  $J_{T|Q}(s)J_{Q|P}(s)=cJ_{T|P}(s)$ throughout $S$, for a single
  nonzero complex constant. This is the form of distance-additive
  composition obtained when the iterated quotient integral and the direct
  one can have different Haar normalizations. Repeated chambers are allowed.
* In `StandardReturnStatement` set $X_s=J_{P|Q}(s)J_{Q|P}(s)$.
  For every $s\in S$ the assertion requires an endomorphism $Z_s$ in the
  $T$-picture such that
  \[
  J_{T|P}(t)X_s=Z_s J_{T|P}(t),\qquad
  J_{P|T}(t)Z_s=X_s J_{P|T}(t)
  \]
  for **all** $t\in S$. This is the naturality expected when the return
  product acts through an endomorphism of the inducing representation.
  An endomorphism acting by separate scalars on different summands can
  have this property. No single scalar on a reducible representation is
  required.
* `StandardActionStatement` also assumes an admissible ambient character.
  For any realizations of the two induced actions by restriction to the
  common compact subgroup, consider a test whose integrated twisted actions
  at $s$ factor through the respective inclusions $i,j$ as $iT,jT'$.
  The assertion is $T'j J_{Q|P}(s)=J_{Q|P}(s)Ti$. This is the restriction
  of intertwining to the fixed spaces under the stated image hypotheses.

`AdjacentTransportReductionStatement` asks for the implication from these
three laws to `AdjacentTransportStatement` at the same universes. The
motivation is to use composition in opposite orders on the two sides of
the wall. Taking ratios removes the constants. Naturality allows one to
move the return product past forward ratios, even at the half shift.
The wall identities already present in the regular block data concern
shifts tangent to the wall and enter separately from these three laws.
