# Cocharacters of integral models of tori: proof

`Langlands.GroupScheme.IntegralModel.torusModelCocharacter` proves exactly
`Langlands.GroupScheme.IntegralModel.TorusModelCocharacterStatement.{u}`.
For a nonarchimedean local field `F : Type u`, a group scheme `T` over `F`,
an integral model `M : LocalFieldIntegralModel F T` whose group
`M.group` is a relative torus over `𝒪[F]` (`RelativeTorus.IsTorus`), and a
cocharacter `ψ : 𝔾_{m,F} ⟶ T`, it gives a cocharacter
`χ : 𝔾_{m,𝒪[F]} ⟶ M.group` with
`Dynamic.baseChangeCocharacter (Spec.algebraMap 𝒪[F] F) χ ≫ M.genericIso.hom = ψ`.
The theorem has no premises.

## Implemented proof

**Split models (any domain).** Let `R` be a domain with fraction field `K`.

- `exists_baseChangeCocharacter_of_isSplitTorus`: if `N.group` is a split
  torus, every cocharacter of the generic group of the model `N` is the
  generic fibre of a cocharacter of `N.group`. Transport the cocharacter
  through `N.genericIso` and a splitting `N.group ≅ splitTorus (Spec R) I`;
  the published `IsSplitTorus.existsUnique_baseChangeCocharacter`
  (`Torus/SplitLatticeBaseChange`) gives the integral cocharacter of the split
  torus, and the splitting carries it back to `N.group`.
- `nonempty_hom_of_isSplitTorus`: let `P` be a model whose group has some
  isomorphism `ε : P.group ≅ 𝔾_{m,R}` (no compatibility with `P.genericIso`
  is required), and let `N.group` be a split torus. Then every homomorphism
  `f` of the generic groups extends to `P.Hom N f`. Compose `f` with the
  generic isomorphism `𝔾_{m,K} ≅ G` obtained from `ε` and `P.genericIso`,
  lift this cocharacter by the previous lemma to `χ`, and take `ε.hom ≫ χ`;
  the compatibility square is an identity between composites of isomorphisms.

**Local fields.** With the canonical valuation-integer algebra from `𝒪[F]` to
`fixedFieldIntegers F` (the instances used in the definition of
`IntegralModel.baseChangeUnramified`):

1. `fixedFieldIntegersIsHenselian F` makes `fixedFieldIntegers F` a Henselian
   local ring, and `fixedFieldResidueIsAlgClosure F` makes its residue field
   algebraically closed. `RelativeTorus.IsTorus.baseChange` and
   `RelativeTorus.IsTorus.isSplitTorus_of_henselian`
   (`Torus/RelativeHenselianSplitting`) show that the group of
   `M.baseChangeUnramified` is a split torus.
2. The group of `(multiplicative 𝒪[F] F).baseChangeUnramified` is the base
   change of `𝔾_{m,𝒪[F]}`, isomorphic to `𝔾_m` over `fixedFieldIntegers F` by
   `Gm.baseChangeIso`. `nonempty_hom_of_isSplitTorus` therefore extends the
   base change of `ψ` to the maximal unramified extension to a homomorphism of
   these two base-changed models; by `Hom.map_mem_integralPoints` it carries
   integral points to integral points.
3. This is the hypothesis of the published `unramifiedSmoothHomExtension`
   (`IntegralModel/UnramifiedSmoothHomExtensionProof`), applied to the smooth
   model `multiplicative 𝒪[F] F` (`multiplicative_isSmooth`,
   `IntegralModel/Multiplicative`) and the model `M`. It gives
   `φ : (multiplicative 𝒪[F] F).Hom M ψ`.
4. `χ := φ.hom`. Since the generic isomorphism of the multiplicative model is
   `Gm.baseChangeIso`, the compatibility square of `φ` is exactly the required
   identity for `Dynamic.baseChangeCocharacter`.

## Provenance and dependencies

This is an internal composition of the published results named above. The
descent from the maximal unramified extension to `𝒪[F]` is the published
extension theorem for homomorphisms of smooth integral models (Kaletha–Prasad,
Corollary 2.10.10 and Remark 2.10.19, as recorded with
`UnramifiedSmoothHomExtensionStatement`); no Galois descent is done here.
