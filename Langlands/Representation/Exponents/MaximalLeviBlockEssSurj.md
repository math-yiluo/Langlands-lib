# Essential surjectivity of induction onto a block

Module
`Langlands.Representation.Exponents.MaximalLeviBlockEssSurj`. There are two declarations: a
general helper in `Langlands.SmoothRep`, and the main theorem in
`Langlands.Aubert.General.RepresentedParabolic`.

This module holds a supporting lemma for Renard, *Représentations des groupes réductifs
p-adiques* (2026), VII.1.3, Corollary (iii), printed p.226 / PDF p.232. That part says that
for every `π` in the block `M(G)_Ω` the natural map `π → i_P^G r_D(π)` is an isomorphism,
and that `r_D : M(G)_Ω → M(M)_D` is an equivalence with inverse `i_P^G`. Here `r_D(π)` is
the `D`-part of `r_P π`. So every object `Y` of the `G(F)`-block is `i_P X`, where `X` is the
`D`-part of `r_P Y`; the proof is on printed pp.226–227 / PDF pp.232–233.
The theorem `leviInduction_essSurj_of_blockInputs` formalizes that step for an **abstract**
block. Its block inputs are hypotheses, so the theorem is conditional. It assumes nothing about
`P` beyond what the Frobenius reciprocity `leviFrobeniusReciprocity` needs: no maximality and
no non-self-associate hypothesis.

Both results are proved. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Helper (namespace `Langlands.SmoothRep`)

`isSubquotient_kernel_of_comp_eq_zero i hi π h hσ`. Let `i : A ⟶ Z` be injective and
`π : Z ⟶ X`, with `π (i a) = 0` for every `a`. Then every subquotient `σ` of `A` is a
subquotient of `kernel π`. Proof: `i` factors through `kernel π` (codomain restriction), the
factored map is still injective, and subquotients are transitive
(`smoothSubquotientTransitivity`).

## Main theorem (namespace `Langlands.Aubert.General.RepresentedParabolic`)

`leviInduction_essSurj_of_blockInputs G hG`. The setting is the one of the published
`leviFrobeniusReciprocity`: a connected reductive `G` over a nonarchimedean local field `k`,
an actual rational parabolic `p : P ⟶ G` with rational Levi `l : M ⟶ P`, unipotent radical
`r : U ⟶ P`, and `hmul`. It uses the normalized functors `r_P = leviJacquetFunctor` and
`i_P = leviInductionFunctor`, in universes `SmoothRep.{0, u, max u v}`. The block data are
arbitrary:

- `Twist`, a predicate on smooth representations of `M(F)` (in the application: being an
  unramified twist of `ρ`);
- `InBlockM`, an object property of `M(F)`-representations (in the application: `M(M)_D`);
- `InBlockG`, an object property of `G(F)`-representations (in the application:
  `M(G)_{[M,D]}`).

Hypotheses:

1. `hclosed`: `InBlockG` is closed under subquotients.
2. `hii`: for every nontrivial `Y` with `InBlockG Y`, `r_P Y` has an irreducible subquotient
   `σ` with `Twist σ`. This is part (ii) of the Corollary.
3. `ha`: `InBlockM X → InBlockG (i_P X)`. This is the into-block part of (iii), proved
   from VI.5.2 and VI.5.4 as `leviInduction_subquotient_isSubquotient_twist` in
   `MaximalLeviBlockInduction`.
4. `hB1`: every `M(F)`-representation `Z` has a surjection `π : Z ⟶ X` onto some `X` with
   `InBlockM X`, and no irreducible subquotient of `kernel π` satisfies `Twist`. This is the
   `D`-splitting: `π` is the projection onto the `D`-part.
5. `hε`: let `X` satisfy `InBlockM X` and let `ε : r_P (i_P X) ⟶ X` satisfy the evaluation
   formula `ε (mk f) = f(1)`. Here `mk` is `Jacquet.Localization.mk` on `i_P X` with the
   unipotent radical `pointImage (r ≫ p)`, and `f(1)` is `Induction.eval` at `1` in the
   inducing representation. Then `ε` is surjective, and every intertwiner
   `g : kernel ε ⟶ X'` with `InBlockM X'` is zero. This is the counit input, in the
   form proved by `leviCounit_blockInput` (module `MaximalLeviBlockFullness`).

Conclusion: every `Y` with `InBlockG Y` is isomorphic to `i_P X` for some `X` with
`InBlockM X`.

### Proof

Fix `Y` with `InBlockG Y`. Apply `hB1` to `r_P Y`: this gives `π : r_P Y ⟶ X`, surjective, with
`InBlockM X` and a twist-free kernel. Frobenius reciprocity (`leviFrobeniusReciprocity` for
`(Y, X)`) gives a bijection `E : Hom(Y, i_P X) ≃ Hom(r_P Y, X)` with the formula
`E η (mk y) = (η y)(1)`. Put `eta := E.symm π : Y ⟶ i_P X`. Let `ε` be the image of the identity
under the bijection for `(i_P X, X)`. Its formula is `ε (mk f) = f(1)`, so `hε` applies to it.

*Naturality.* `π z = ε (r_P(eta) z)` for every `z`. Since `mk` is surjective
(`Jacquet.Localization.mk_surjective`), it suffices to check it on `z = mk y`. There both sides
equal `(eta y)(1)`, by the two Frobenius formulas.

*Injectivity of `eta`.* Let `K` be the kernel of `eta`. Suppose `K` is nontrivial. It lies in
the block (`hclosed`), so (`hii`) `r_P K` has an irreducible subquotient `σ` with `Twist σ`.
The map `r_P(K ↪ Y)` is injective because `r_P` is exact
(`leviJacquetFunctor_map_injective`). Composed with `π` it is zero: on `mk x` it gives
`(eta x)(1) = 0`. By the helper, `σ` is a subquotient of `kernel π`, which `hB1` excludes. So
`K` is trivial and `eta` is injective.

*Surjectivity of `eta`.* Let `C` be the cokernel of `eta`, with quotient map `q`. Suppose `C`
is nontrivial. It is a quotient of `i_P X`, so it lies in the block (`ha`, `hclosed`), and
(`hii`) `r_P C` has an irreducible subquotient `σ` with `Twist σ`. Apply `hB1` to `r_P C`, giving
`π_C : r_P C ⟶ X_C` with `InBlockM X_C` and a twist-free kernel. The composite
`g = r_P(q) ∘ (kernel ε ↪ r_P i_P X)` is surjective. For `w = mk f`, choose `z` with
`π z = ε w`, using surjectivity of `π`. Then `w - r_P(eta) z` lies in `kernel ε` by naturality,
and `g` maps it to `r_P(q)(w) = mk (q f)`, because `q ∘ eta = 0`. By `hε`, `π_C ∘ g = 0`; since `g`
is surjective, `π_C = 0`. The helper, applied with `i = 𝟙`, then puts `σ` in `kernel π_C`,
which `hB1` excludes. So `C` is trivial and `eta` is surjective.

The bijective intertwiner `eta` gives the isomorphism `i_P X ≅ Y` (`SmoothRep.mkIso`).

## Use in the target

With `Twist`, `InBlockM` and `InBlockG` taken from the encoding of
`MaximalLeviBlockStatements`, the theorem gives the essential-surjectivity conjunct of part
(iii); `maximalLeviBlock_essSurj` (module `MaximalLeviBlockAssembly`) makes this
instantiation. There `hii` is part (ii), proved in `maximalLeviBlock_irreducible_detection`
(module `MaximalLeviBlockStatementsFromInputsProof`) from the VII.1.3 Theorem. `ha` comes from
`MaximalLeviBlockInduction`, `hB1` from `MaximalLeviBlockSplitting`, and `hε` from
`leviCounit_blockInput` (module `MaximalLeviBlockFullness`).
