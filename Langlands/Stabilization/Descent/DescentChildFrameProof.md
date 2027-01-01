# Geometric compatibility of ordinary child parameters

`DescentChild.frame` proves `DescentChild.FrameStatement`. It constructs the
geometric reading for the coordinate and stable class conventions of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.1.1–3, pp. 749 and 756, in the ordinary child used in VII.9.7,
pp. 931–932. The inputs are the frame, inner form, model and pair
comparison in the statement. The pinned twist is the identity. The proof
uses ordinary prenorms throughout and requires neither special prenorms
nor surjectivity of the stable class map.

## Global classes

For a rational semisimple point the automorphisms of the preserved Borel
pair imply equality of both subgroup ranges with their transforms. This
gives the quasi-semisimplicity used by `MW.cls`. The map `cls` identifies
two points exactly when their stable orbits are equal. For the forward
direction lift the set of stably conjugate points through the quotient,
using the equivalence `stableConjugacy`. For the reverse direction use
reflexivity and equality of the orbits. Thus choosing a point in each
orbit, applying `chiOrd`, and transporting by `C.phi` gives the required
injection. Injectivity of the ordinary map comes from
`mwPrenormRealization`. The same orbit calculation shows that the
injection has the prescribed value at every representative.

## The origins and the transporter

Write `d` for the geometric group isomorphism of `D` and `b` for its
twisted origin, so the map on the space is `a ↦ d(a) b`. Write `i` for
the framed torus inclusion. Since the pinned twist acts trivially, the
equivariance and injectivity of `i` force the torus twist to be trivial.
Hence the inclusion of the centre into the torus descends through the
quotient of origins. The torus and origin maps in the rational chart are
`d⁻¹(i(t))` and `d⁻¹(i(z) b⁻¹)`, where `z` represents the origin.
Multiplication gives the translation rule. Centrality of `i(z)` and
`D.compatible_apply` give the required twisted commutation rule, even
when the twist of the rational chart is nontrivial.

Take an ordinary prenorm `X` of the rational point and a positive
parameter associated to `X`, using `mwPrenormRealization`. The ordinary
class equation and `MW.parameter_of_associated` identify its class, and
`C.phi_mk` and `C.mu` give the model class and torus value. Let `x` be the
prenorm transporter and `y` the transporter taking the point of `X` to
the framed torus. With the endpoint convention `g⁻¹ a θ(g)`, take
`g = d⁻¹(x⁻¹ y⁻¹)`. Write $\phi(a)=d(a)b$ on geometric points. Since
$d(\theta(g))=b\,d(g)b^{-1}$, the two transporters compose in the order
shown by the calculation

$$
\phi(g^{-1}a\theta(g))
  = d(g)^{-1}\phi(a)d(g)
  = y\bigl(x\phi(a)x^{-1}\bigr)y^{-1}
  = y X.\mathrm{point}\,y^{-1}
  = i(t).
$$

By injectivity of $\phi$ the endpoint is the product of the displayed
torus and origin maps at $(t,[1])$. The rule `M.present_mk` identifies
this presentation with the torus value of the positive parameter.
Finally `reindex` transports all equations along the given identification
of the coordinate objects. Agreement of the class injections makes the
resulting pair represent `P.chi O` for each orbit `O` of the given system.
