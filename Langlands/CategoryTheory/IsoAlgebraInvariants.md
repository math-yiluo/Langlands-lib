# Invariants of algebras with invertible structure morphism and a right adjoint

Module `Langlands.CategoryTheory.IsoAlgebraInvariants`, namespace `Langlands.IsoAlgebra`.

The module works with weil-conjectures' category `Endofunctor.IsoAlgebra T` of an endofunctor
`T : D ⥤ D`: its objects are pairs \((M, \varphi)\) of an object \(M\) and an isomorphism
\(\varphi : T M \cong M\), and its morphisms are the morphisms of underlying objects commuting
with the structure isomorphisms. It constructs a right adjoint of the functor
\(N \mapsto (L N, e_N)\) given by a functor \(L : C \to D\) with an isomorphism
\(e : T \circ L \cong L\) (in Lean `e : L ⋙ T ≅ L`), when \(L\) has a right adjoint \(R\) and
\(T\) is an equivalence. The right adjoint takes the invariants of an automorphism of \(R M\).

This is standard category theory, not taken from a source. Its use in the Library is
condensed geometric-fibre descent (`Langlands.Correspondence.Laumon.GeometricFiberWeilRightAdjoint`).
There \(L\) is the pullback \(p^*\) to the geometric fibre and \(T\) is the pushforward along the
inverse geometric Frobenius.

Composition is diagrammatic: `f ≫ g` is \(g \circ f\).

## Invariants

For a category \(C\) with equalizers:

- `trivial C : C ⥤ IsoAlgebra (𝟭 C)` sends \(N\) to \((N, \mathrm{id}_N)\) and a morphism to
  itself.
- `aut K` is the structure morphism \(K \to K\) of an algebra `K : IsoAlgebra (𝟭 C)`, an
  automorphism; `comm_aut` records that morphisms of algebras commute with it.
- `invariants C : IsoAlgebra (𝟭 C) ⥤ C` sends \((N, \alpha)\) to the equalizer of \(\alpha\) and
  \(\mathrm{id}_N\), the invariants of \(\alpha\). A morphism \(\phi\) is sent to the morphism of
  equalizers induced by its underlying morphism (`invariants_map_ι`).
- `trivialHomEquiv N K` is the bijection between morphisms \((N, \mathrm{id}) \to (M, \alpha)\)
  and morphisms \(N \to \operatorname{eq}(\alpha, \mathrm{id})\). A morphism of algebras
  \((N, \mathrm{id}) \to (M, \alpha)\) is a morphism \(f : N \to M\) with
  \(f \gg \alpha = f\), that is, one factoring through the equalizer.
- `trivialInvariantsAdjunction C : trivial C ⊣ invariants C` is the adjunction with these
  bijections (`Adjunction.mkOfHomEquiv`). Naturality in \(N\) is associativity of composition;
  naturality in \(K\) is `invariants_map_ι`.
- `trivial C` is additive for preadditive \(C\), and so is `invariants C`. The latter follows from
  the adjunction (Mathlib's `Adjunction.right_adjoint_additive`), using the preadditive structure
  of weil-conjectures on `IsoAlgebra (𝟭 C)`.

## The right adjoint of a fixed structure

Let \(L : C \to D\), \(T : D \to D\) and \(e : T \circ L \cong L\) (in Lean `e : L ⋙ T ≅ L`).

- `ofCompIso e : C ⥤ IsoAlgebra T` sends \(N\) to \((L N, e_N)\) and \(f\) to \(L f\).
- `exchangeIso e : L ⋙ T ≅ 𝟭 C ⋙ L` is \(e\) followed by the inverse of the left unitor of \(L\).
  It is the exchange isomorphism of \(L\) between the identity of \(C\) and \(T\), in the form
  required by weil-conjectures' transport `IsoAlgebra.mapOfNatIso`.
- `ofCompIsoIso e : ofCompIso e ≅ trivial C ⋙ IsoAlgebra.mapOfNatIso (exchangeIso e)` states that
  `ofCompIso e` is `trivial C` followed by transport along \(L\). Its components are identities.
  The structure morphism of the transported algebra is \(e_N \gg \mathrm{id} \gg L(\mathrm{id})\).

Now let `adj : L ⊣ R`, let \(T\) be an equivalence and let \(C\) have equalizers.

- `ofCompIsoRightAdjoint e adj : IsoAlgebra T ⥤ C` is
  `IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e)) ⋙ invariants C`.
  Here `IsoAlgebra.mateIso adj (exchangeIso e) : R ⋙ 𝟭 C ≅ T ⋙ R` is weil-conjectures' mate of
  the inverse of `exchangeIso e`, an isomorphism because \(T\) is an equivalence. Its component
  at \(M\) is the composite of the unit \(R M \to R L R M\), the morphism
  \(R(e^{-1}_{R M})\) and \(R T\) applied to the counit \(L R M \to M\). Thus a pair
  \((M, \varphi)\) is sent to the invariants of the automorphism
  \(R M \to R(T M) \xrightarrow{R \varphi} R M\).
- `ofCompIsoAdjunction e adj : ofCompIso e ⊣ ofCompIsoRightAdjoint e adj` composes
  `trivialInvariantsAdjunction C` with weil-conjectures' `IsoAlgebra.mapOfNatIsoAdjunction`, the
  adjunction between transports along \(L\) and \(R\) induced by \(L \dashv R\) when the exchange
  isomorphism of \(R\) is the mate of the inverse of that of \(L\)
  (`IsoAlgebra.mateEquiv_natTrans_eq_mateIso_hom`, true by definition). It then transfers the
  composite along `ofCompIsoIso e` (`Adjunction.ofNatIsoLeft`).
- `ofCompIsoRightAdjoint e adj` is additive when \(C\) and \(D\) are preadditive and \(T\) and
  \(R\) are additive. It is a composite of additive functors: weil-conjectures' instance
  `IsoAlgebra.additive_mapOfNatIso` gives the first and the instance above the second.

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
