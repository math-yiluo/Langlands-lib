# Compact operator comparison and isolation

`KPSectionOrbitRelation C hr ν F U d x hx` compares the linear orbital integral at
$x$ with $d$ times the projected cover integral over $x^n$. Here $x^n$ is regular
elliptic. Both integrals use the same orbital measure for every compatible choice
of geometric measures for the linear group of determinant norm one. The cover
test lives on the quotient by the lifted split centre.

The following steps are derived from `KPSectionOperatorExpansion`, which already
assumes the requisite support in the two class expansions. They implement the
summation and extraction steps of the comparison argument in Flicker and Kazhdan,
*Metaplectic correspondence*, Theorem 19.

* `KPSectionOperatorExpansion.compare` takes the orbital relation at every such
  root, multiplies both sides by the rational centralizer covolume and sums by
  power class using `KPSectionPowerExpansion.compare`. The linear trace is
  $nd$ times the cover trace because there are $n$ root classes.
* `KPSectionOperatorExpansion.isolate` starts with this trace equality. Suppose
  both orbital integrals vanish off the specified power class and the weighted
  linear terms agree above it. Then `KPSectionPowerExpansion.isolate` gives the
  relation for the weighted terms of this class. Regular ellipticity of the root
  implies compactness of the rational centralizer quotient. Its compatible
  measure is regular and nonzero, so its total mass is finite and nonzero.
  Cancelling this mass gives the orbital relation at the specified root.
