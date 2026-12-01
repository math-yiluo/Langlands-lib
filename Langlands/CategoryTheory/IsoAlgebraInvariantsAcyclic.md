# Acyclicity for the invariants of an automorphism

Module `Langlands.CategoryTheory.IsoAlgebraInvariantsAcyclic`, namespace `Langlands.IsoAlgebra`.
It builds on `Langlands.CategoryTheory.IsoAlgebraInvariants`. That module defines the category
`IsoAlgebra (𝟭 C)` of pairs \((N, \alpha)\), where \(\alpha\) is an automorphism of an object
\(N\) of \(C\), and \(\alpha\) is written `aut K` for `K = (N, α)`. It also defines the
invariants functor `invariants C`, sending \((N, \alpha)\) to the equalizer of \(\alpha\) and the
identity, and the right adjoint `ofCompIsoRightAdjoint e adj` of `ofCompIso e`.

The module proves two acyclicity results. Acyclicity is weil-conjectures'
`Functor.rightAcyclic` (`WeilConjectures/CategoryTheory/Abelian/RightDerived/Acyclic.lean`):
\(R^q F A = 0\) for all \(q > 0\), for the classical right derived functors computed with
injective resolutions.

- If `IsoAlgebra (𝟭 C)` has injective resolutions, the invariants functor `invariants C` is
  acyclic on every pair \((N, \alpha)\) for which \(\alpha - 1\) is an epimorphism
  (`invariants_rightAcyclic_of_epi`).
- The right adjoint `ofCompIsoRightAdjoint e adj` is acyclic on a pair \(K = (M, \varphi)\)
  under two hypotheses on \(K\): \(M\) is acyclic for the right adjoint \(R\) of \(L\), and the
  automorphism of \(R M\) transported from \(\varphi\), minus the identity, is an epimorphism
  (`ofCompIsoRightAdjoint_rightAcyclic`). This also uses categorical hypotheses: `IsoAlgebra T`
  and the target category \(D\) have injective resolutions, \(L\) preserves monomorphisms, and
  coproducts indexed by \(\mathbb Z\) exist and are exact in \(D\). The notation and the
  precise statement are in the last section.

These are the standard facts behind the computation of the continuous cohomology of
\(\widehat{\mathbb Z}\) by invariants and coinvariants of a generator (Beilinson, Bernstein and
Deligne, *Faisceaux pervers*, (5.1.2.3)–(5.1.2.4)). Here they are formulated in arbitrary
abelian categories.

## Injective pairs

Let \(C\) be preadditive with binary biproducts, and let \(K = (N, \alpha)\).

- `extensionStr K` is the automorphism \((x, y) \mapsto (\alpha x + y, y)\) of
  \(N \oplus N\). Its inverse is \((x, y) \mapsto (\alpha^{-1}(x - y), y)\). The pair
  `extension K` \(= (N \oplus N, \texttt{extensionStr K})\) is an extension of \((N, 1)\) by
  \(K\), and `toExtension K : K ⟶ extension K` is the inclusion of the first summand.
- `exists_comp_aut_sub_id_eq_id`: if \(K\) is injective in `IsoAlgebra (𝟭 C)`, then
  \(\alpha - 1\) has a right inverse \(s\): \((\alpha - 1) \circ s = 1\), written in Lean as
  `s ≫ (aut K - 𝟙 K.carrier) = 𝟙 K.carrier`. *Proof.* The inclusion `toExtension K` is a
  monomorphism, so by injectivity it has a retraction \(r\), a morphism of pairs. Write \(g\)
  for its underlying morphism \(N \oplus N \to N\). Then \(g \circ \mathrm{inl} = 1\) and
  \(\alpha \circ g = g \circ \texttt{extensionStr K}\). Put \(s = g \circ \mathrm{inr}\). Then
  \((\alpha - 1) \circ s = g \circ (\mathrm{inl} + \mathrm{inr}) - g \circ \mathrm{inr} = 1\)
  (`comp_aut_sub_id_eq_id_of_retraction`).
- The instance `epi_aut_sub_id_of_injective`: for injective \(K\), \(\alpha - 1\) is a
  (split) epimorphism.

## Acyclicity of the invariants

Let \(C\) be abelian.

- `invariantsι K` is the inclusion of the invariants into \(N\), and `invariantsLift` is the
  factorization through it of a morphism on which \(\alpha\) acts trivially. The simp lemmas
  `invariantsι_aut`, `invariantsι_aut_sub_id`, `invariants_map_invariantsι` and
  `invariantsLift_invariantsι` record the defining equations, and `comm_aut_sub_id` records that
  morphisms of pairs commute with \(\alpha - 1\).
- `shortExact_of_shortExact_map_forget`: a short complex of pairs is short exact if its
  underlying short complex in \(C\) is. Conversely, `shortExact_underlying` writes the
  underlying short exact sequence with the underlying morphisms.
- `epi_aut_sub_id_X₃`: in a short exact sequence \(0 \to K_1 \to K_2 \to K_3 \to 0\) of pairs,
  if \(\alpha_2 - 1\) is an epimorphism, so is \(\alpha_3 - 1\). This holds because
  \((\alpha_3 - 1) \circ g = g \circ (\alpha_2 - 1)\) and \(g\) is an epimorphism.
- `epi_invariants_map_g`: in such a sequence, if \(\alpha_1 - 1\) is an epimorphism, then
  \(\mathrm{inv}(K_2) \to \mathrm{inv}(K_3)\) is an epimorphism. This is the segment
  \(\mathrm{inv}(K_2) \to \mathrm{inv}(K_3) \to \operatorname{coker}(\alpha_1 - 1)\) of the
  snake lemma for the endomorphism \(\alpha - 1\) of the sequence. The proof is a diagram
  chase with Mathlib's refinements (`Mathlib.CategoryTheory.Abelian.Refinements`). An invariant
  section \(y\) of \(K_3\) lifts, after refinement, to a section \(x\) of \(K_2\). Then
  \((\alpha_2 - 1) x\) lies in \(K_1\), and after refinement it equals \((\alpha_1 - 1) w\).
  Finally \(x - w\) is invariant and maps to \(y\).
- `invariants_rightAcyclic_of_epi`: if `IsoAlgebra (𝟭 C)` has injective resolutions and
  \(\alpha - 1\) is an epimorphism, then \(K\) is acyclic for `invariants C`. *Proof.*
  weil-conjectures' criterion `Functor.rightAcyclic_of_epi_map_g`, applied to the property
  "\(\alpha - 1\) is an epimorphism". The criterion needs three things: the property holds
  for injectives (`epi_aut_sub_id_of_injective`), it passes to the cokernel of a short exact
  sequence whose first two terms have it (`epi_aut_sub_id_X₃`), and the functor maps such
  sequences to epimorphisms (`epi_invariants_map_g`). The invariants are left exact, being a
  right adjoint (`trivialInvariantsAdjunction`).

## The right adjoint of `ofCompIso`

Let \(C\) and \(D\) be abelian, \(L : C \to D\) with right adjoint \(R\) (`adj : L ⊣ R`),
\(T\) an additive autoequivalence of \(D\), \(R\) additive, and
\(e : T \circ L \cong L\) (Lean `e : L ⋙ T ≅ L`). For a pair \(K = (M, \varphi : T M \cong M)\)
of `IsoAlgebra T`:

- `transportAut e adj K` is the automorphism of \(R M\) obtained from \(\varphi\) by
  transport along \(R\). It is the structure automorphism of the image of \(K\) under
  weil-conjectures' `IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))`. By
  definition, `ofCompIsoRightAdjoint e adj` sends \(K\) to the invariants of
  `transportAut e adj K`.
- `TransportAutSubIdEpi e adj K` is the proposition that `transportAut e adj K - 𝟙` is an
  epimorphism.
- `preservesMonomorphisms_mapOfNatIso_exchangeIso` and `injective_mapOfNatIso_mateIso_obj`:
  if \(L\) preserves monomorphisms, the transport along \(R\) sends injective pairs to
  injective pairs, being right adjoint (weil-conjectures'
  `IsoAlgebra.mapOfNatIsoAdjunction`) to the transport along \(L\), which preserves
  monomorphisms.
- `injective_carrier_of_injective`: if coproducts indexed by \(\mathbb Z\) exist in \(D\) and
  are exact, the underlying object of an injective pair is injective. The forgetful functor is
  right adjoint to weil-conjectures' free functor `IsoAlgebra.Free.adjunction`, which
  preserves monomorphisms.
- **`ofCompIsoRightAdjoint_rightAcyclic`**: assume that `IsoAlgebra T` and \(D\) have
  injective resolutions, that \(L\) preserves monomorphisms, and that coproducts indexed by
  \(\mathbb Z\) exist and are exact in \(D\). If \(M\) is \(R\)-acyclic and
  `TransportAutSubIdEpi e adj K` holds, then \(K\) is acyclic for
  `ofCompIsoRightAdjoint e adj`. Both hypotheses on \(K\) are used. *Proof.* Again by `Functor.rightAcyclic_of_epi_map_g`, now for
  the property "\(M\) is \(R\)-acyclic and `transportAut e adj K - 𝟙` is an epimorphism". The
  three conditions are checked as follows.
  - An injective pair has this property: its underlying object is injective, hence
    \(R\)-acyclic, and its transport is injective, so its \(\alpha - 1\) is an epimorphism.
  - The transport along \(R\) sends a short exact sequence of pairs with \(R\)-acyclic first
    term to a short exact sequence. This uses weil-conjectures'
    `ShortComplex.ShortExact.map_of_rightAcyclic` on the underlying sequence, and then
    `shortExact_of_shortExact_map_forget`.
  - Then the property passes to cokernels: by weil-conjectures'
    `ShortComplex.ShortExact.rightAcyclic_X₃` for \(R\), and by `epi_aut_sub_id_X₃` for the
    transported pairs.
  - `epi_invariants_map_g`, applied to the transported sequence, gives the required
    epimorphisms.

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
