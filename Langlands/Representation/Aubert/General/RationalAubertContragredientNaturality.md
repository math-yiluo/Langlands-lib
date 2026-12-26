# Natural commutation of the connected Aubert functor with the contragredient

The module `Langlands.Representation.Aubert.General.RationalAubertContragredientNaturality`
defines the proposition
`Langlands.Aubert.General.RationalPointFamily.RationalAubertContragredientNaturalCommutationStatement`,
with universe parameters `u` and `v`. The module states the proposition and does not
prove it.

## Statement

For every nonarchimedean local field `k` (in `Type u`) and every connected
reductive group scheme `G` over `k`, with a maximal split torus `i : T ⟶ G`, a
generic cocharacter `ν` and a linear order on `aubertRoots hG i ν`, there is a
natural isomorphism

`ι.op ⋙ contragredientFunctor ⋙ D ≅ ι.op ⋙ D.op ⋙ contragredientFunctor`

of functors from the opposite of the full subcategory of finite-length complex
smooth representations of `G(k)` to all smooth representations. Here:

- `ι` is the inclusion of the full subcategory of finite-length representations,
  `(SmoothRep.finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)).ι`,
  with representation carriers in `max (u + 1) v`, as in
  `RationalAubertFunctorInvolutivityStatement`;
- `D` is the connected Aubert functor `rationalAubertFunctor.{u, v} hG i ν hi hν`
  of the module `Langlands.Representation.Aubert.General.RationalAubertFunctor`;
- `contragredientFunctor` is the smooth contragredient `X ↦ X^∨`
  (`Langlands.SmoothRep.contragredientFunctor`).

On objects the isomorphism reads `D(X^∨) ≅ (D X)^∨` for finite-length `X`, and
naturality is with respect to all morphisms of finite-length representations.

The group `G(k) = RationalPoint k G.X` carries the canonical `pointTopology`.
The proposition installs, as local instances, the affineness of `G` and its
smoothness from `hG`, and the topological-group structure
`rationalPoint_isTopologicalGroup k G`, which the smooth contragredient needs.
Positive characteristic, nonsplit groups and the empty set of simple roots are
all included.

## Provenance

Cheng and Kaletha, *The Aubert and Bernstein involutions for disconnected groups*,
arXiv:2607.10660v1 (literature `cheng-kaletha-2607-10660-v1`, file
`Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`),
§2.5, Proposition 2.5.4(4), printed p. 12: the Aubert duality `D_A^G` commutes with
the contragredient functor. Their `D_A^G` is the cokernel of the last differential
of the Aubert complex on each factor `R_t(G)` (§2.4, Definition 2.4.4, p. 11), the
construction that `rationalAubertFunctor` implements on the components of the
decomposition by cuspidal support. The present proposition restricts the
commutation to finite-length representations. In the source it comes from
Proposition 2.5.3(5) and (6): the cohomological duality `D_B^G` commutes with the
contragredient (attributed there to Y. Cheng, *Homological duality commutes with
contragredient*, 2026), and `D_B^G ≅ D_A^G ∘ (−)^∨` (Bernstein, Bezrukavnikov and
Kazhdan, Selecta Math. 24 (2018)).

The module `Langlands.Representation.Aubert.General.RationalAubertInvolutivityReduction`
proves that this proposition is equivalent to
`RationalAubertFunctorInvolutivityStatement`, the natural involutivity
`D ∘ D ≅ id` on finite-length representations (Proposition 2.5.4(1) of the same
source).
