# The length of a central coinduction

This module computes the length of the central coinduction `centralCoind` of the module
`CentralCoinduction` in the setting of the Library's descent comparison
`exists_piRepresentation_equiv_comp_of_descent` (module `CoinductionDescent`).

Notation: \(Q\) is a normal subgroup of finite index of a group \(H\), \(\varphi : Q \to L\) a
homomorphism, \(Z\) a subgroup of the centre of \(L\) with a character \(\omega\), and
\(K = Z\,\varphi(Q)\). A map `lift : H → L` satisfies
\(\mathrm{lift}(w)\,\varphi(q)\,\mathrm{lift}(w)^{-1} = \varphi(wqw^{-1})\) (`hlift`), and every
element of \(L\) lies in \(\mathrm{lift}(w)\,Z\) for some \(w\) (`hgen`); then \(K\) is normal
(the Library's `sup_range_normal`). \(\rho\) is an irreducible complex representation of \(H\)
whose restriction \(\rho|_Q\) is compatible with \(\varphi\) and \(\omega\)
(`CentralDescentCompatible`).

## Schur's lemma

`finrank_intertwiningMap_self_of_isIrreducible`: if the endomorphisms of an irreducible complex
representation form a finite-dimensional space, that space has dimension one. The endomorphism
algebra is a finite-dimensional division algebra over \(\mathbb{C}\) (Mathlib's
`IsAlgClosed.algebraMap_bijective_of_isIntegral`), identified with the module endomorphisms by
`IntertwiningMap.equivAlgEnd`.

## Intertwiners into pullbacks

For representations \(\tau, \sigma\) of \(L\) on which \(Z\) acts through \(\omega\):

- `centralExtensionIntertwining`: an intertwiner from a compatible representation of \(Q\) to
  \(\tau \circ \varphi\) intertwines its extension to \(K\) (`centralExtension`) with the
  restriction \(\tau|_K\); the underlying linear map is the same.
- `restrictionIntertwiningEquiv`: the intertwiners \(\tau\circ\varphi \to \sigma\circ\varphi\)
  are the intertwiners \(\tau|_K \to \sigma|_K\), since every element of \(K\) is a product
  \(z\,\varphi(q)\) and \(Z\) acts by the same scalars on both sides.
- `finrank_comp_intertwiningMap_self`: let \(K\) be normal of finite index containing every
  commutator, and \(\tau\) irreducible and isomorphic to its twists by the characters trivial on
  \(K\). If the endomorphisms of \(\tau\circ\varphi\) form a finite-dimensional space, its
  dimension is \([L:K]\). By `restrictionIntertwiningEquiv` it is the dimension of the
  endomorphisms of \(\tau|_K\), which the Library's `finrank_restriction_intertwiningMap`
  (module `RestrictionHomCount`) gives as \([L:K]\) times the dimension of the endomorphisms of
  \(\tau\); the latter is one by Schur's lemma.

## Results in the descent setting

- `exists_isCoatom_centralCoind`: if \(K\) has finite index, the central coinduction \(\Theta\)
  of \(\rho|_Q\) has a maximal proper subrepresentation. \(\rho|_Q\) is finitely generated
  (`FiniteIndexRestriction.finite_asModule`), hence so are its descent to \(\varphi(Q)\) and the
  extension \(U\) to \(K\). Since \(U\) is isomorphic to its conjugates by elements of \(L\)
  (`nonempty_equiv_conjugate_rangeExtension`), the restriction of \(\Theta\) to \(K\) is
  isomorphic to \([L:K]\) copies of \(U\) (`coindRestrictionEquivPi`), so \(\Theta\) is finitely
  generated over \(L\). It is nonzero, as it contains the extension by zero of a nonzero vector,
  and a nonzero finitely generated module has a maximal proper submodule.
- `exists_intertwining_of_comp_ne_zero` proves uniqueness up to twist. Assume \(K\) has finite
  index and contains every commutator, \(\sigma\) is irreducible, and \(Z\) acts on both
  \(\tau\) and \(\sigma\) through the same \(\omega\). Given nonzero intertwiners
  \(\rho|_Q \to \tau\circ\varphi\) and \(\rho|_Q \to \sigma\circ\varphi\), and isomorphisms of
  \(\tau\) with its twists by the characters trivial on \(K\), there is a nonzero intertwiner
  \(\sigma \to \tau\). The two given intertwiners extend to \(K\)
  (`centralExtensionIntertwining`). The Library's
  `exists_intertwining_comp_subtype` (module `FiniteIndexTransfer`, applied with the
  normal subgroup \(K\) and the operators of \(U\), which contain those of \(\rho|_Q\) and are
  permuted by conjugation with \(\rho(w)\)) gives a nonzero intertwiner
  \(\sigma|_K \to \tau|_K\). Then `exists_twist_intertwining_of_finiteIndex` (module `FiniteIndexTwist`) gives a character
  \(\chi\) trivial on \(K\) and a nonzero intertwiner \(\sigma \to \tau\otimes\chi\), composed
  with an isomorphism \(\tau\otimes\chi \cong \tau\).
- `exists_repLength_centralCoind_eq`: let \(K\) have finite index and contain every commutator,
  let the endomorphisms of \(\rho|_Q\) form a finite-dimensional space, and suppose every
  irreducible representation of \(L\) on which \(Z\) acts through \(\omega\) is isomorphic to its
  twists by the characters trivial on \(K\). Then \(\Theta\) has finite length \(k\) with
  \[ k^2 = [L:K]\cdot \dim \mathrm{End}_Q(\rho|_Q). \]

## Proof of the length statement

Let \(M\) be a maximal proper subrepresentation of \(\Theta\) and \(W = \Theta/M\), irreducible
by `isIrreducible_quotient_of_isCoatom`, with quotient map \(F \neq 0\). \(Z\) acts on \(W\)
through \(\omega\), because it does on \(\Theta\) (`coind_apply_of_central`). By
`exists_apply_extendByZero_ne_zero` there is \(v_0\) with \(F(\mathrm{ext}(v_0)) \neq 0\), where
\(\mathrm{ext}\) is extension by zero; \(T_0 = F \circ \mathrm{ext}\) is a nonzero intertwiner
\(\rho|_Q \to W\circ\varphi\) (by `coind_extendByZero` and `rangeExtension_range`). With
`exists_intertwining_of_comp_ne_zero` applied to \(T_0\), the hypotheses of
`exists_piRepresentation_equiv_comp_of_descent` hold for \(W\) (\(\rho|_Q\) is semisimple by
`FiniteIndexRestriction.isSemisimpleRepresentation_comp`), which gives \(k\) and an isomorphism
\[ (W\circ\varphi)^k \cong (\rho|_Q)^{c}, \qquad c = [L:K]. \]
Here \(k > 0\), as the right side is nonzero. The Library's
`finiteDimensional_finrank_end_of_piEquiv` gives
\(k^2 \dim\mathrm{End}(W\circ\varphi) = c^2 \dim\mathrm{End}_Q(\rho|_Q)\), and
\(\dim\mathrm{End}(W\circ\varphi) = c\) by `finrank_comp_intertwiningMap_self`; cancelling \(c\)
gives \(k^2 = c \dim\mathrm{End}_Q(\rho|_Q)\).

For the length, apply \(\Theta\) to the isomorphism (`centralCoindEquiv`) and distribute over
the products (`centralCoindPiEquiv`): \(k\,\ell(\Theta(W\circ\varphi)) = c\,\ell(\Theta)\).
By `nonempty_centralCoind_comp_equiv_pi`, \(\Theta(W\circ\varphi) \cong W^{c}\), of length \(c\)
since \(W\) is irreducible. So \(kc = c\,\ell(\Theta)\) in `ℕ∞`; the length is not infinite since
\(kc\) is finite and \(c \neq 0\), and cancelling \(c\) gives \(\ell(\Theta) = k\).

## Provenance

The statement is a counting form of Clifford theory for the central coinduction. It is derived
from the Library results named above and from Mathlib; no outside source is followed for the
argument.
