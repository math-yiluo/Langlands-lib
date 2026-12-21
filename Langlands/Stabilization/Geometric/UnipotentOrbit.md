# Unipotent representatives modulo a central torus

`Langlands.Stabilization.Geometric.UnipotentOrbitStatement` concerns the
orbital indices in a distribution basis `D` for a global K-group, central
torus and character over a number field, at a finite set of places $S$.
An element of a component product is unipotent if, at each place and in
every algebraic matrix representation, its matrix minus the identity is
nilpotent.

* For each orbital class $c$, the label `D.orbital c` belongs to `D.Γunip`
  if and only if $c$ contains a unipotent representative in the domain
  `Z.domain S` of some component.
* In any component product, if $x$ is unipotent and $h$ is arbitrary, then
  $z h x h^{-1}$ is unipotent if and only if $z=1$ in $Z(F_S)$. Here $z$
  acts through the specified embedding for the component.

The second condition explains why passing to orbits modulo the torus
retains the distinction between unipotent conjugacy classes. The first
condition concerns only the image of `D.orbital`. The basis can also have
nonorbital indices with identity semisimple class.

## Origin

This is a derived identification for the semisimple parts and unipotent
terms in Arthur, *A stable trace formula I. General expansions*, §1,
pp. 17–19 around (1.3), and §2, pp. 29–30 around (2.6)
(`arthur-stable-trace-formula-I`). The basis specifies the semisimple
class by a Jordan decomposition on a lift. The identity class means its
semisimple factor lies in the common torus. Removing that factor gives a
unipotent lift. Conversely, the torus acts by semisimple central elements,
so uniqueness of Jordan components detects the torus factor of a translated
unipotent element. These assertions do not compare orbital measures.
