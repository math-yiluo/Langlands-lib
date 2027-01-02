# Incidence through restriction

`restrMap h` restricts a morphism along the subgroup inclusion `h`, keeping
its linear map. These results derive the incidence laws for `Sel.up` from
smooth Maschke semisimplicity and the natural projectors of `LocalCenter.Action`.

`separate` detects each nonzero vector of a smooth module by a map to a
simple constituent. Take an atom in the cyclic group algebra module it
generates, use `Components.simple_piece` and extend the identity of that
atom to a retraction. Its kernel cannot contain the generator. Consequently
`Sel.up_trans` can insert a simple intermediate constituent into any
nonzero incidence. Conversely compose with an embedding, using Schur's
lemma. `Sel.up_self` follows by testing identity maps and using that
nonzero maps of simples are isomorphisms.

For an invariant selection the restricted projector commutes with the
larger group by `translate_conj` and `Sel.Moves.act`. On a simple module a
selected constituent makes the projector nonzero, hence injective, and
idempotence makes it the identity. This proves `Sel.keep_up_iff` for any
chosen simple constituent and `Sel.keep_up_iff_all` for all of them. In
the absence of selected constituents the projector is zero by
`Components.ext`. Naturality along restricted morphisms then extends
the equality of projectors `Sel.act_up` to every smooth module. Only
compactness and invertibility for groups where semisimplicity is used
are required. No finite rank or absolute simplicity hypothesis enters.
