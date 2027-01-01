# Correcting the Galois action by a raw parameter

`DescentAmbientActionStatement` is an internal comparison for the
prenorm coordinates of a fixed `MW.Frame`. It uses any pair `p` in
these coordinates. In the application `p` is the raw pair at the
chosen representative, before adjustment to another chamber.

Write $w_\sigma$ for `p.omega σ`. The `gal` action on absolute roots
first applies `Q.galOrbit σ`, then transports the resulting character
by $w_\sigma$. The formula in `acts` is tested on the full geometric
torus for every representative carrying this Weyl action on the
quotient. The statement requires that this root action be unique.
It also asks for commutation with the twist, preservation of the
Cartan integers, and preservation of the active set at `p.mu`.

The two integral actions `fixed` and `quotient` transport the coroots
of `prePair` and `endoPair`, respectively, for every absolute root.
They commute with `Fold.project`, the map from the fixed cocharacters
through the ambient torus to the quotient. Uniqueness is asserted
only for the permutation action on absolute roots.

The construction comes from the Weyl normalizers of the frame and
the ordinary Galois transports of geometric roots. The cocycle identity
in `StableParameters.Pair` is the multiplication law needed for the
corrected action. The fixed point equation uses the central translation
in `Model.base_apply`. This translation evaluates trivially on the
root norms, so the signed activity test is preserved. No preservation
of an ambient positive system by the corrected action is imposed.
