# Base change of projection morphisms

For an adjunction `F ⊣ G` between monoidal categories, with `F` oplax
monoidal, the projection morphism `G A ⊗ B ⟶ G (A ⊗ F B)` is
`Adjunction.projectionMorphism` (from the Weil conjectures package). This
module proves that projection morphisms are compatible with base change along
a square of monoidal functors, first for abstract monoidal categories and then
on cochain complexes, where the result gives the compatibility of the
chain-level tensor comparison `unitChainB` (module
`Langlands.CategoryTheory.DerivedUnitConeTensor`) with the exchange
`DerivedCone.unitExchangeSnd` (module
`Langlands.CategoryTheory.DerivedUnitConeExchange`).

## Section `Counit`

* `map_projectionMorphism_comp_counit_of_oplax adj A B`: for an oplax monoidal
  left adjoint `F`, `F` of the projection morphism at `(A, B)` followed by the
  counit at `A ⊗ F B` is the comonoidal structure map `δ F (G A) B` followed by
  the counit at `A` tensored with `F B`. This is the identity
  `map_projectionMorphism_comp_counit` of
  `Langlands.CategoryTheory.DerivedUnitConeTensor`, stated with only an oplax
  monoidal structure on `F` instead of a monoidal one. The proof unfolds the
  projection morphism as a transpose and applies `Adjunction.homEquiv_counit`.

## Section `BaseChange`

Let `J ⊣ R` (with `J : 𝒳 ⥤ 𝒴`) and `J' ⊣ R'` (with `J' : 𝒳' ⥤ 𝒴'`) be
adjunctions between monoidal categories, and let `T : 𝒳 ⥤ 𝒳'` and
`g : 𝒴 ⥤ 𝒴'` be lax monoidal functors.

* **`projectionMorphism_baseChange adj adj' c m hc hm A X`.** Assume `J`, `J'`
  oplax monoidal, let `c : T ⋙ J' ⟶ J ⋙ g` be compatible with the monoidal
  structures in the form

  `J'(μ_T(X, Y)) ≫ c_{X⊗Y} ≫ g(δ_J(X, Y)) = δ_{J'}(T X, T Y) ≫ (c_X ⊗ c_Y) ≫ μ_g(J X, J Y)`

  (hypothesis `hc`), and let `m : R ⋙ T ⟶ g ⋙ R'` satisfy
  `J'(m_A) ≫ ε'_{g A} = c_{R A} ≫ g(ε_A)` (hypothesis `hm`; the mate of `c`
  satisfies it, by `mateEquiv_counit`). Then for `A` in `𝒴` and `X` in `𝒳`,

  `μ_T(R A, X) ≫ T(π(A, X)) ≫ m_{A ⊗ J X} = (m_A ▷ T X) ≫ π'(g A, T X) ≫ R'((g A ◁ c_X) ≫ μ_g(A, J X))`,

  where `π` and `π'` are the projection morphisms of the two adjunctions.
  The proof compares the transposes under `J' ⊣ R'`: both sides become
  `δ_{J'} ≫ (c_{R A} ⊗ c_X) ≫ (g(ε_A) ▷ g(J X)) ≫ μ_g(A, J X)`, using the
  naturality of `c`, `μ_g` and `δ_{J'}`, the hypotheses and
  `map_projectionMorphism_comp_counit_of_oplax` for both adjunctions.
* **`projectionChain_baseChange adj adj' a c m ha hc hm K P`.** Assume moreover
  that `J`, `J'` are monoidal, let `I : 𝒳 ⥤ 𝒵`, `I' : 𝒳' ⥤ 𝒵'` and
  `S : 𝒵 ⥤ 𝒵'` be lax monoidal, let `a : I ⋙ S ⟶ T ⋙ I'` satisfy

  `μ_S(I X, I Y) ≫ S(μ_I(X, Y)) ≫ a_{X⊗Y} = (a_X ⊗ a_Y) ≫ μ_{I'}(T X, T Y) ≫ I'(μ_T(X, Y))`

  (hypothesis `ha`), let `c : T ⋙ J' ≅ J ⋙ g` be an isomorphism whose inverse
  satisfies the same identity with `S`, `I`, `I'` replaced by `g`, `J`, `J'`
  (hypothesis `hc`), and let `m` satisfy `hm` for `c.hom`. Write `B(K, P)` for
  the composite `μ_I(R J K, P) ≫ I(π(J K, P) ≫ R(μ_J(K, P)))`, a morphism
  `I R J K ⊗ I P ⟶ I R J (K ⊗ P)`, and `B'` for the same composite for the
  primed data. Write `x_K = a_{R J K} ≫ I'(m_{J K} ≫ R'(c⁻¹_K))`. Then

  `μ_S(I R J K, I P) ≫ S(B(K, P)) ≫ x_{K⊗P} = (x_K ⊗ a_P) ≫ B'(T K, T P) ≫ I'(R'(J'(μ_T(K, P))))`.

  The proof derives the form of `hc` used by `projectionMorphism_baseChange`
  for `c.hom` from the hypothesis on `c.inv` (using `δ_J ≫ μ_J = 𝟙`), proves
  the identity in `𝒳'` obtained by removing `I'`, from
  `projectionMorphism_baseChange`, the naturality of `m` and of the projection
  morphism, and then transports it along `a` with `ha` and the naturality of
  `μ_{I'}`.

## Section `Chain`

Let `𝒜`, `𝒢`, `𝒮`, `𝒜'`, `𝒢'`, `𝒮'` be Grothendieck abelian categories with
closed braided monoidal structures whose tensor products are additive in each
variable, so that their categories of cochain complexes are monoidal. Let
`j ⊣ r` with `j : 𝒜 ⥤ 𝒢` and `j' ⊣ r'` with `j' : 𝒜' ⥤ 𝒢'` be adjunctions of
additive functors, let `i : 𝒜 ⥤ 𝒮`, `i' : 𝒜' ⥤ 𝒮'`, `t : 𝒜 ⥤ 𝒜'`,
`s : 𝒮 ⥤ 𝒮'` and `g : 𝒢 ⥤ 𝒢'` be additive functors, and let
`a : i ⋙ s ⟶ t ⋙ i'` and `c : t ⋙ j' ≅ j ⋙ g`. The degreewise functors on
cochain complexes of `i`, `i'`, `t`, `s`, `g` are lax monoidal and those of
`j`, `j'` are monoidal.

* **`unitChainB_unitExchangeSnd adj adj' a c ha hc K P`.** Assume that `a`
  applied degreewise satisfies the identity `ha` above with respect to the
  tensorators of the degreewise functors of `s`, `i`, `i'` and `t`, and that
  `c.inv` applied degreewise satisfies the same identity for `g`, `j`, `j'`
  and `t` (hypothesis `hc`). Then, for cochain complexes `K` and `P` over `𝒜`,
  with `b = DerivedCone.unitExchangeSnd adj adj' a c` (whose component at `M`
  is `a_{r j M} ≫ i'(mate(c)_{j M} ≫ r'(c⁻¹_M))`, `unitExchangeSnd_app`)
  applied degreewise,

  `μ_s(i r j K, i P) ≫ s(unitChainB adj K P) ≫ b_{K⊗P} = (b_K ⊗ a_P) ≫ unitChainB adj' (t K) (t P) ≫ i' r' j'(μ_t(K, P))`.

  This is the identity that `Langlands.DerivedTensorCone.unitChainTensorData`
  of the two adjunctions needs for the comparison `b` in the exchange of
  mapping cone triangles. The proof applies `projectionChain_baseChange` to
  the adjunctions of `j ⊣ r` and `j' ⊣ r'` on cochain complexes
  (`Adjunction.mapHomologicalComplex`), with `a`, `c` and the mate
  `mateEquiv adj adj' c.hom` applied degreewise; the hypothesis `hm` holds
  degreewise by `mateEquiv_counit`.
