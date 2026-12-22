# Sum over the real K-space components

In the real case of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.4.11 and I.5.7, fix one endoscopic datum, one
auxiliary realization and prescribed semisimple sets $O,U$. Suppose each
component has a continuous quotient transfer $L_i$ with `supportData` for
$O_i,U$, including the normalized matching equations, the dense regular
locus, and the class parameter and Jordan hypotheses. Use a finite
enumeration of the components and compatible component measures.

* `sumTests` sends a test to the sum of the $L_i$ on its component
  restrictions. `sumMatching` uses the coefficients selected by the given
  data. Its regular row set is the intersection of the component row sets.
  `sumTests_isTransfer` follows by summing the component equations using
  `ArchOrbital.Family.isTransfer`.
* Extension by zero followed by the sum is $L_i$ by `sumTests_inject`.
  This transports the given component support data to `sumSupport` for the
  sum map, without any additional matching hypothesis on the sum.
* With continuity of the stable orbital functions in their regular variable,
  `sumGeom` is the resulting measured transpose on the geometric subspaces.
  `sumGeom_pairing` is the transpose identity from `KTranspose`.
  `sumGeom_component` first passes to Haar coordinates and then restricts
  to a component. The result evaluated at $f$ is the input distribution in
  its own Haar coordinate applied to $L_i f$.

The sum here runs over source components for a single datum. The argument
does not use the surjectivity assertion for the sum over endoscopic data.
