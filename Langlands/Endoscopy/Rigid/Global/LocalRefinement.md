# The local refined element from the common lift

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §4.2, forms
\[
  \dot s_v=(s_{\rm sc}\dot y'_v,y''_v).
\]
This module constructs that point in quotient torus coordinates and
identifies the corresponding `IsRefinedEndoscopicDatum` for given
ordinary local group and torus data.

`LocalTorusComparison` compares cocharacters of the pinned torus of the
local endoscopic group with those of the chosen global maximal torus
of the ambient group. It includes a homomorphism on geometric units
and preservation of the specified finite central subgroup on roots of
unity. `Matches` requires the dual torus embeddings to agree up to
conjugation by an element of the endoscopic dual group, using the
conjugator in `CommonLift`.

`extend` constructs the unique map on the quotient torus lattice to
the product of the adjoint lattice and the free quotient of the
fundamental group. The derived center calculation supplies its geometric
kernel test. `barPoint` evaluates the two factors displayed above on
the two coordinates. Its pullback along the finite quotient is the
ordinary torus comparison applied to the projected local product.
Under `Matches`, conjugating back gives the adjusted local element,
since that element commutes with the endoscopic dual group.

`existsUnique_local` applies the prescribed refinement theorem. It
uses the local dual and endoscopic group realizations, compatibility of
the pinned tori and central embedding, a reductive matrix model, a
dense Weil projection and semisimplicity of central elements. The
adjusted local datum has trivial cocycle by construction. Uniqueness
holds for the displayed torus coordinates with the comparison, the
global lift and the local factors fixed. Existence of the ordinary
comparison and the group realizations is separate from this calculation.
