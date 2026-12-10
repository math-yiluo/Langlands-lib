# Lifting sections near a compact set

For a short exact sequence of sheaves of modules, a section of the
quotient over an open neighborhood of a set lifts after shrinking that
neighborhood if degree-one cohomology of the kernel vanishes near the
set. The proof works for arbitrary subsets. Its use for compact boxes
is the section lifting step in Cartan's Exposé 19, §2
(`cartan-1951-52-seminaire-expose-19-stein-proof`).

The proof embeds the kernel into the first injective of a resolution.
The map extends over the middle sheaf by injectivity and induces a map
from the quotient to the cokernel of that embedding. This cokernel
embeds as the cocycles in the next term of the resolution. Thus each
section of the original quotient determines a degree-one class, and
the construction commutes with restriction.

On a smaller neighborhood where the class vanishes, a primitive in the
first term and the restricted quotient section agree in the cokernel.
The original middle sheaf is the pullback of that cokernel diagram by
the short five lemma. Evaluation preserves the pullback, so the two
compatible sections determine the required lift.
