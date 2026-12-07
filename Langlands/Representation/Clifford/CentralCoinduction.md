# Coinduction through a central character

Let \(\varphi : Q \to L\) be a group homomorphism, \(Z\) a subgroup of the centre of \(L\) and
\(\omega\) a character of \(Z\). Write \(K = Z\,\varphi(Q)\), the subgroup `Z ⊔ φ.range`; it is
a product of commuting subgroups. This module builds, from a complex representation
\(\rho\) of \(Q\), a representation of \(L\) by first extending \(\rho\) to \(K\) and then
coinducing to \(L\), and it proves the facts about this construction that a counting argument
with lengths of representations needs.

## Finite products

`repLength_piRepresentation` states that the length of a finite product of representations
is the sum of the lengths. It is Mathlib's `Module.length_pi_of_fintype`, transported along
the Library's identification `piAsModuleEquiv` of the product with a product of modules.
`repLength_piRepresentation_const` is the case of \(n\) copies of one representation, of
length \(n\) times its length (in `ℕ∞`).

## The extension and the coinduction

`CentralDescentCompatible Z φ ω ρ` is the condition under which \(\rho\) extends to \(K\) with
\(Z\) acting through \(\omega\): the kernel of \(\varphi\) acts trivially, and every \(q\) with
\(\varphi(q) \in Z\) acts by the scalar \(\omega(\varphi(q))\). These are the hypotheses `hker`
and `hcompat` of the Library's `rangeExtension` (module `CoinductionDescent`) for the restriction
of a representation of a larger group, stated here for an arbitrary representation of an
arbitrary group \(Q\).

- `centralExtension Z φ hZ ω ρ h` is the representation of \(K\) obtained by descending
  \(\rho\) to \(\varphi(Q)\) (`descendRepresentation`) and extending through \(\omega\) with the
  Library's `KazhdanPatterson.centralCharacterExtension`. `centralExtension_mk` gives its value
  \(\omega(z)\,\rho(q)\) at \(z\,\varphi(q)\), and `exists_eq_commutingProductHom` states that
  every element of \(K\) has this form.
- `centralCoind Z φ hZ ω ρ h` is the coinduction of `centralExtension` along the inclusion of
  \(K\) in \(L\) (Mathlib's `Representation.coind`). By `mem_centralCoind_iff`, its space consists
  of the functions \(f : L \to V\) with \(f(z\,\varphi(q)\,y) = \omega(z)\,\rho(q)\,f(y)\).

## Functoriality, products and exactness

- `centralExtensionMap` and `centralCoindMap` carry an intertwiner \(f\) of compatible
  representations to intertwiners of the extensions and of the coinductions; the latter acts by
  composing functions with \(f\) (`centralCoindMap_apply`). `centralCoindEquiv` carries an
  equivalence to an equivalence.
- `CentralDescentCompatible.pi` states that a product of compatible representations is
  compatible, and `centralCoindPiEquiv` identifies the coinduction of a product with the product
  of the coinductions, componentwise.
- `centralCoindMap_injective` and `range_centralCoindMap_eq_ker` are pointwise: values of a
  function in the kernel of the coinduced second map lie in the image of the first, and the
  pointwise preimage is again a coinduced function because \(f\) is injective.
  `centralCoindMap_surjective` assumes that \(K\) is normal in \(L\). It chooses a coset
  representative \(r(y)\) of \(y\) in \(K \backslash L\) (with \(y\,r(y)^{-1} \in K\)),
  preimages \(s\) of the values at representatives, and sets
  \(a(y) = U(y\,r(y)^{-1})\,s(x(r(y)))\), where \(U\) is the extension.
- `repLength_centralCoind_eq_add`: for normal \(K\), the lengths of the coinductions add up
  along a short exact sequence of compatible representations, by the Library's
  `repLength_eq_add_of_exact`.

## Coinduction of a restriction

Let \(K\) be a normal subgroup of finite index of \(L\) containing every commutator, so that
\(L/K\) is a finite abelian group, and let \(\tau\) be a representation of \(L\) isomorphic to its
twists \(\tau \otimes \chi\) (`Langlands.twist`) by all characters \(\chi\) of \(L\) trivial on
\(K\).

`nonempty_coind_restriction_equiv_pi` states that the coinduction to \(L\) of the restriction of
\(\tau\) to \(K\) is isomorphic to \([L:K]\) copies of \(\tau\). The proof writes the
isomorphism down. To a family \((x_\chi)\) indexed by the characters \(\chi\) of \(L/K\) it
assigns the coinduced function
\[ y \longmapsto \tau(y)\Big(\sum_\chi \chi(yK)\,x_\chi\Big). \]
Its inverse uses the vectors \(v_f(a) = \tau(o_a)^{-1} f(o_a)\) at the chosen representatives
\(o_a\) of the cosets \(a \in L/K\) (which do not depend on the representative, by
`coind_restriction_apply_out`) and the averages
\[ x_\chi = |L/K|^{-1} \sum_{a \in L/K} \chi(a)^{-1}\, v_f(a). \]
The two orthogonality relations for the finite abelian group \(L/K\) show that the maps are
mutually inverse. The proof uses `sum_character_val` for the sum over quotient elements and
`sum_characters_apply` for the sum over characters. The first map intertwines the product of
the twists \(\tau \otimes \chi\) with the coinduction. The
twists are then replaced by \(\tau\), and the characters of \(L/K\), of which there are \([L:K]\)
(`card_characters_eq`), are enumerated by `Fin [L:K]`.

`centralDescentCompatible_comp` states that the pullback \(\tau \circ \varphi\) of a
representation \(\tau\) of \(L\) on which \(Z\) acts through \(\omega\) is compatible, and
`centralExtension_comp` that its extension to \(K\) is the restriction of \(\tau\) to \(K\).
Together with the previous result this gives `nonempty_centralCoind_comp_equiv_pi`: if
\(K = Z\,\varphi(Q)\) is normal of finite index and contains every commutator, and \(\tau\) is
isomorphic to its twists by the characters trivial on \(K\), then the central coinduction of
\(\tau \circ \varphi\) is isomorphic to \([L:K]\) copies of \(\tau\).

## Provenance

The constructions are the usual extension of a representation through a central character and
coinduction from a subgroup of finite index, as in Clifford theory. The identification of the
coinduction of a restriction with a sum of twists is the standard decomposition of
\(\mathrm{Ind}_K^L(\tau|_K) \cong \tau \otimes \mathrm{Ind}_K^L 1\) together with the
decomposition of the regular representation of the finite abelian group \(L/K\) into its
characters; the module proves the special form it states directly.
