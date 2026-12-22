# Localization of the stable component group

In Arthur, *A stable trace formula II. Global descent formulas*, §2 p. 25,
(2.9) uses the global component group for the orbit of the unipotent
index. The local ambiguity on p. 14 uses a product over the places. This
module constructs the map relating the two when the local tuple is the
localization of the chosen global representative.

Let $A$ be a connected reductive group over $F$, $s\in A(F)$, and let
$e:A_L\simeq B$ over an extension $L/F$ identify the local model. The
base change of the **full** centralizer, with its inclusion followed by
$e$, represents the centralizer of $e(s_L)$. To prove this, identify the
extension of the section via coefficient points with the pullback used in
`pointCentralizer_baseChange`, then transport the represented subgroup
along $e$. Uniqueness of representatives yields `centralizerIso` with
its inclusion formula, over arbitrary fields.

In characteristic zero the full centralizers are smooth. Applying
`Components.Model.extendPoints` to this isomorphism gives an injective map
on rational points of the component schemes. For a component of a global
$K$-group, `stableDiagonal` takes the product of these maps using the
specified localizations of the component at $v\in S$. For nonempty $S$
evaluation at any one place proves injectivity. `stableDiagonalAt` allows
the same tuple to be indexed through an extension, subject to equality
in the disjoint union of local tuples. No surjectivity onto the product
or comparison for merely stably conjugate representatives is asserted.
