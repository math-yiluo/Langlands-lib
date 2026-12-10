# Cartan subalgebras and infinitesimal characters of basic inducing data

Module `Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence`.

Let `R` be a linear real reductive group of inner type and `(P, δ, ν)` basic data
(`ParabolicPair.IsBasicData`: `P` is cuspidal, and `δ` is an irreducible discrete series
representation of `M = P.zeroLevi` or a unitary nondegenerate limit of discrete series of `M`;
`ν` is any element of `P.ComplexDual`). This module proves the predicate
`BasicDataInfinitesimalCharacterData R` of the module
`Langlands.Representation.RealReductive.Bridge.BasicLineInfinitesimalCharacterProof`: the Lie
algebra of `M` has a θ-stable Cartan subalgebra, and the Harish-Chandra space of `δ` has an
infinitesimal character. Both facts are standard; the module derives them from Library
statements.

## Results

- `LieSubalgebra.isCartanSubalgebra_map e H` (namespace `Langlands.RealReductive`): the image of
  a Cartan subalgebra `H` under an isomorphism of Lie algebras `e` is a Cartan subalgebra.
  Nilpotence transfers through the isomorphism `H ≃ e(H)`; for self-normalization, an element
  `e(y)` of the normalizer of `e(H)` gives `y` in the normalizer of `H`, which is `H`.
- `exists_hasSpecifiedInfinitesimalCharacter R dπ h`: if every element of the centre of
  `U(𝔤_ℂ)` acts by a scalar through `dπ` (`HasInfinitesimalCharacter dπ`), then these scalars
  form an algebra character `χ` of the centre with
  `HasSpecifiedInfinitesimalCharacter R dπ χ`. If the space is zero, any character works (the
  module uses the one that factors through the zero map `𝔤_ℂ → ℂ`). Otherwise the scalar
  embedding `ℂ → End(V)` is injective, and the ring and algebra laws of `χ` follow from those of
  the action of the centre.
- `ParabolicPair.zeroLeviLieAlgebraEquiv P`: the Lie algebra `𝔪 = P.zeroLeviLieAlgebra` (a
  subalgebra of `𝔤`) and the Lie algebra of the group `M` (a subalgebra of `𝔸`) are isomorphic
  as real Lie algebras through the identity of `𝔸`. The Library theorem `zeroLeviLieAlgebra`
  shows that the two consist of the same elements of `𝔸`.
- `ParabolicPair.IsCuspidal.exists_isThetaStableCartan hP`: for a cuspidal parabolic pair the
  Lie algebra of `M` has a θ-stable Cartan subalgebra (`P.zeroLevi.IsThetaStableCartan`). Proof:
  cuspidality gives a Cartan subalgebra `𝔥` of `𝔪` contained in `R.realKAlgebra`, so
  `X† = -X` for every `X ∈ 𝔥`. Its image under
  `zeroLeviLieAlgebraEquiv` is a Cartan subalgebra by the first result, and the Cartan involution
  `X ↦ -X†` of the Lie algebra of `M` fixes each of its elements, so it maps the image onto
  itself.
- `ParabolicPair.IsBasicData.exists_infinitesimalCharacter hM h`: if `M` is of inner type, then
  the Harish-Chandra space of `δ` has an infinitesimal character
  (`HasInfinitesimalCharacterOnHarishChandraModule`). Proof: `δ` is irreducible and unitary
  (`IsBasicData.isIrreducible`, `IsBasicData.isUnitary`), hence admissible (`isAdmissible_of_isIrreducible_isUnitary`); the Library theorem
  `irreducibleAdmissibleCharacters`, applied with the inner type of `M` to the Harish-Chandra
  module of `δ` (`isHarishChandraModuleOf_harishChandra`), shows that the centre of `U(𝔪_ℂ)`
  acts on it by scalars, and the previous result turns these scalars into an algebra character.
- `basicDataInfinitesimalCharacterData R hR hS51 : BasicDataInfinitesimalCharacterData R`, for
  `R` of inner type and assuming `LanglandsDecompositionStatement`. That statement makes the Levi
  of every parabolic pair of inner type; `zeroLevi_isInnerType` (module
  `Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType`) passes this to `M`, and the
  two previous results give the Cartan subalgebra and the infinitesimal character.
