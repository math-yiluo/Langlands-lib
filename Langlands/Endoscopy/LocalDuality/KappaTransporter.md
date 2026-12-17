# The sign of the κ-weight for the inverse transporter

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Definition 1.7.1,
p. 16, weights a rational orbit by the character evaluated on its relative
class. The descent equation in §8.2, p. 145, determines the sign when one
uses the left action convention of `StableOrbit.transporterCocycle`.

For an equivariant group isomorphism e from the stabilizer of a fixed
base point x to a commutative group A, `orbitWeight e he χ` maps a
locally constant first cohomology class into H¹ of A by e, applies χ
and takes the underlying complex number. Here he certifies equivariance.
In particular, one can apply this function to `StableOrbit.invariant`.

`KappaTransporterStatement` assumes `KappaCharacterStatement` and
`TorusDualityStatement`. For a torus over a nonarchimedean local field F,
a separable closure K, an equivariant integral chart and a fixed parameter
κ, it states existence and uniqueness of a character χ satisfying
`IsKappaCharacter` and the following rule. Take A = T(K) and let the
absolute Galois group act compatibly on a group B and a B-set X, with
locally constant orbits in B. Identify the stabilizer of x in B with A
by e. For a locally constant cocycle j in A write aσ for the element
of B underlying e⁻¹(jσ). Suppose that for every σ,

\[
 g^{-1}a_\sigma\sigma(g)=1.
\]

Then the statement gives a transporter b with underlying element g⁻¹,
whose invariant maps to the class of j, with complex weight χ([j]).
Indeed the equation gives aσ = g σ(g)⁻¹ = b⁻¹σ(b). Since aσ fixes x,
the point b · x is Galois fixed. The image of the transporter cocycle
is exactly j, giving the asserted sign.

This is the cohomological calculation under a descent equation for all
Galois elements. The single Frobenius equation on completed loop points
in §8.2 motivates it. Relating such points to locally constant Galois
cocycles requires a separate comparison.
