# The compact map from induced traces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.3(ii), pp. 938–941, characterize ${}^c\phi_{\tilde M}$
by the traces of induced elliptic representations. The proof of
VIII.1.4(6), p. 944, uses uniformity in the compact open level. This
module gives the construction from explicit spectral inputs with Haar
measures fixed, as in the proof on p. 939.

The source is the space of Schwartz–Bruhat tests on the acting group
in an origin chart. The target `O.compact.Q` is the quotient by the
common kernel of the orbital distributions in `O`. For the application
these are the twisted orbital integrals on the Levi. `CompactSpectrum`
indexes inducing families by `I`, intended to include the inducing Levi
and elliptic representation modulo imaginary twists. The trace at
$(i,\mu)$ is a linear form on this quotient. The relation `weyl` records
identifications of presentations, allowing a scalar $c$ in the equality
of the two traces. The following hypotheses specify the representation
theory required.

* The twisted weighted character theory of [81], §§2.7 and 5.4 in
  the bibliography of Mœglin–Waldspurger, supplies the linear rational
  families of `CompactCharacter`. `Matches` requires the Weyl change of
  variables for their stripped integrands, with the second character
  rescaled by $c$. `rescale` implements this by scaling the test.
* `FiniteAtLevel` is the fixed-vector finiteness input on p. 941 in a
  form for the original characters. Outside finitely many families
  depending on the input level, the weighted character evaluated at
  the section of the affine origin vanishes off its poles.
* `PaleyWiener` gives the required part of the twisted trace Paley–Wiener
  theorem ([42], Th. 3.3, [81], Th. 6.1, cited on p. 941) for this orbital
  quotient. The traces separate classes. For each finite set of families
  one compact open level on the Levi suffices to realize every system
  of trigonometric polynomials supported there and respecting `weyl`.
  The uniformity is the one used on p. 944.

`CompactPhiStatement` assumes these inputs. It asserts unique existence of
a complex linear map $T$ satisfying

$$
  \operatorname{trace}_{i,\mu}(T f) = {}^cJ_i(f,\mu)
$$

for every test, index and imaginary parameter. Every such map admits
representatives at an output level depending only on the input level.
`compactPhi` selects the map from unique existence and the statement
includes its trace formula. The hypotheses leave the construction of
the inducing representations and the verification of twisted
Paley–Wiener on the given quotient to the local weighted character theory.
