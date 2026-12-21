# Sign of the involution, admissibility and conjugated terminal cokernels

This file supplements [Extension](Extension.md) and [ComplexAction](ComplexAction.md) with
four facts used in the index-two case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504),
Appendix B, §§B.4–B.5. There `X` is the group of rational points of
\(\tilde G = G\rtimes\langle\theta\rangle\), `H` that of `G`, and `ε` the element acting by
the pinning-preserving involution `θ`.

Notation: `P M U` is a family of parabolic, Levi and radical subgroups indexed by the
removed roots, `F : FamilyTwist P M U` a continuous automorphism `F.θ` with a bijection
`F.a` of the roots carrying the family onto itself, `Complex.Terminal … A k` the terminal
cokernel in degree `k` of the normalized induction–Jacquet complex of `A`, and
`terminalTwist … T k` the semilinear map of terminal cokernels induced by a linear map `T`
with \(T(A(g)v) = B(\theta g)\,T v\) (see [ComplexAction](ComplexAction.md)).

## Changing the sign of the involution

- `valueMap_neg`, `termTransport_neg`, `degreeTwist_neg`, `terminalTwist_neg`: replacing
  `T` by `-T` changes the sign of the induced map on unnormalized Jacquet coinvariants,
  on each induced term, on each degree and on each terminal cokernel. All four maps are
  built from `T` by linear operations: the coinvariant map is `[v] ↦ [T v]`, the term map
  is `f ↦ [T] ∘ f ∘ θ⁻¹`, the degree map multiplies the term maps by orientation signs,
  and the terminal map is induced on the quotient.
- `terminalExtension_neg`: for the extended action of `X` on the terminal cokernel
  (`terminalExtension`, in which `ε` acts by the terminal map of the involution `E`),
  replacing `E` by `-E` gives the twist of the action by the quotient character
  `D.character` of `X` with kernel `H`:
  \[ \mathrm{terminalExtension}(-E) = \mathrm{terminalExtension}(E)\otimes\chi . \]
  This is the compatibility of the twisted Aubert complex with the quotient character:
  the two extensions of the same representation of `H` differ by `χ`, and so do their
  terminal cokernels. The proof compares the two actions on `H` and off `H` using
  `terminalTwist_neg`.

## Admissibility through an open subgroup

- `isAdmissible_of_comp_subtype`: if `H` is an open subgroup of a topological group `X` and
  the restriction of a representation `σ` of `X` to `H` is admissible, then `σ` is
  admissible. A vector fixed by an open subgroup `K` of `H` is fixed by the image of `K`,
  which is open in `X`; and the vectors fixed by an open subgroup `K` of `X` lie in those
  fixed by the open subgroup `K ∩ H` of `H`, which form a finite-dimensional space.

## An irreducible piece of the restriction

- `exists_isAtom_comp`: for a normal subgroup `H` of finite index and an irreducible
  representation `σ` of `X`, the restriction of `σ` to `H` has an atom in its lattice of
  subrepresentations, that is an irreducible subrepresentation. It applies
  `FiniteIndexRestriction.exists_finite_atoms`, which writes the restriction as the sum of
  finitely many atoms; there is at least one, since `σ` is nonzero.

## The terminal cokernel of a conjugated representation

Let `W` be a smooth representation of `G` (any group carrying the family `P M U`) and
suppose `F.θ` and `F.a` are involutions.

- `conjugateRep F W`: the smooth representation \(W\circ\theta\), \(g \mapsto W(\theta g)\).
- `conjugateTransport`, `conjugateTransportInv`: the terminal maps of the identity
  \(W\circ\theta\to W\) and \(W\to W\circ\theta\), which satisfy the semilinearity condition
  of `terminalTwist` because `θ` is an involution; `conjugateTransport_inv` and
  `conjugateTransportInv_transport` say they are mutually inverse (by
  `terminalTwist_terminalTwist`).
- `conjugateTerminalEquiv`: the resulting isomorphism of representations of `G` between the
  terminal cokernel of \(W\circ\theta\) and the terminal cokernel of `W` composed with `θ`:
  \[ \mathrm{Terminal}_k(W\circ\theta) \;\cong\; \mathrm{Terminal}_k(W)\circ\theta . \]
  So the complex of the conjugate is the conjugate of the complex, without any
  computation of its terms.

## Semilinear endomorphisms from separation

- `exists_conjugation_of_separation`: now take `G = H` an index-two subgroup with data
  `D : IndexTwo H`, `F.θ` equal to conjugation by `ε` (`hF`) and `F.a` involutive. Let `W`
  be irreducible with irreducible terminal cokernel in degree `k`, and assume the
  separation property for the pair \((W\circ\theta, W)\): an isomorphism between their
  terminal cokernels in degree `k` comes only from an isomorphism
  \(W\circ\theta\cong W\) (`hsep`). If `e` is a nonzero linear map of the terminal cokernel
  of `W` with \(e\circ\rho(g) = \rho(\theta g)\circ e\), then there is a nonzero linear map
  `f` of `W` with \(f\circ W(g) = W(\theta g)\circ f\).

  Proof: the kernel and the image of `e` are subrepresentations, so `e` is bijective since
  the terminal cokernel is irreducible and `e ≠ 0`. Then `e` is an isomorphism
  \(\mathrm{Terminal}_k(W)\cong\mathrm{Terminal}_k(W)\circ\theta\), and composing with
  `conjugateTerminalEquiv` gives
  \(\mathrm{Terminal}_k(W\circ\theta)\cong\mathrm{Terminal}_k(W)\). By `hsep` there is an
  isomorphism \(\varphi : W\circ\theta\cong W\), and `f` is its inverse, nonzero because
  `W` is nonzero.

  This is the step of AGIKMS, §B.5, that excludes, for a restriction
  \(\tilde\pi|_G = \pi\oplus\pi^\theta\) with \(\pi\not\cong\pi^\theta\), an isomorphism
  between \(\hat\pi\) and its `θ`-conjugate. The paper argues with the Aubert involution
  commuting with `θ`; here the separation property of the terminal cokernels of `H` is a
  hypothesis. Combined with the irreducibility criterion of the terminal cokernel of an
  index-two extension, whose hypothesis is a statement about such maps `e` and `f`, it
  gives irreducibility of the terminal cokernel under `X`.
