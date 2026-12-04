# Evaluation on the universal pro-étale cover

Let `X` be a scheme, `t : Spec Ω ⟶ X` a geometric point (`Ω` algebraically closed), `Λ` a
commutative ring and `B` a sheaf of `Λ`-modules on the small étale site of `X`. Write
`ν^* B = (comparisonUpperStar (ModuleCat Λ) X).obj B` for its pullback to the small pro-étale
site. This module reads sections of `ν^* B` over a weakly étale `X`-scheme in the étale stalk
`B_t`. For a finite locally constant sheaf of modules over a finite commutative ring, evaluation
at the base point of the universal profinite étale cover `U.cover t₀ ⟶ X` of a chosen system of
universal covers `U` is bijective, and evaluation at the inverse-transported base point gives the
étale stalk monodromy action. For an arbitrary `B` the evaluation need not be bijective.

## Declarations

- `proEtaleCoverStalkEval t B z hz`: for an object `P` of the pro-étale site and a lift
  `z : Spec Ω ⟶ P.left` of `t` (`hz : z ≫ P.hom = t`), the germ of a section of `ν^* B` over `P`
  at the point `z` of the geometric pro-étale point `geometricProEtalePoint t`, followed by the
  identification of the pro-étale stalk with the étale stalk `B_t`
  (`etaleToProEtaleGeometricStalkIso`, from `ProEtaleGeometricGermComparison`).
- `proEtaleCoverStalkEval_restrict`: for a morphism `a : Q ⟶ P` of the site, evaluating the
  restriction along `a` at `z` equals evaluating at `z ≫ a.left`.
- `proEtaleHomToEtale a ha`: the morphism from a pro-étale object `P` to the pro-étale object of an
  étale `X`-scheme `Q`, given by `a : P.left ⟶ Q.left` over `X`.
- `proEtalePullEtaleSection B a ha`: the pullback of a section of `B` over `Q` to a section of
  `ν^* B` over `P` (the unit of the comparison adjunction, then restriction along
  `proEtaleHomToEtale a ha`).
- `proEtaleCoverStalkEval_pullEtaleSection`: the evaluation of such a pulled-back section at `z` is
  the étale germ of the original section at the point `z ≫ a` of `Q`.

For a universal cover `U : UniversalCovers X Ω₀`, a geometric point
`t₀ : Spec (AlgebraicClosure Ω₀) ⟶ X`, a finite coefficient ring `Λ` and a finite locally constant
sheaf `B₀` (`hB : IsFiniteLocallyConstantSheaf B₀`), with `p = U.proj t₀ : U.cover t₀ ⟶ X` and
base point `U.pt t₀`:

- `surjective_proEtaleCoverStalkEval`: every element of the stalk is the evaluation at
  `U.pt t₀` of a section over `ProEt.mk p`.
- `bijective_proEtaleCoverStalkEval`: this evaluation is bijective.
- `proEtaleUniversalCover_eval_inverseTransport`: for a group `π` acting naturally on the fibre
  functor and `g : π` with image `γ` in `Aut (fiber t₀)`, evaluating a section at
  `U.pt t₀ ≫ (U.transport γ).inv` equals applying `hB.galoisRep t₀ π g` to its evaluation at
  `U.pt t₀`.

## Proofs

Restriction compatibility is the naturality of germs at a point of a site
(`GrothendieckTopology.Point.toPresheafFiber_w`); for pulled-back étale sections it is combined
with `etaleToProEtaleGeometricStalkIso_germ`.

Surjectivity: an element of the stalk is the germ of a section over some finite étale `Q` at a
point `w` of the fibre (`exists_germ_finiteEtale`, from `FiniteEtaleMonodromyScalarExtension`);
the universal cover maps to `Q` by a unique
morphism over `X` sending the base point to `w` (`U.bijective_fiber`), and the pullback of the
section along it evaluates to the given element.

Bijectivity: the sections over `ProEt.mk p` are identified, through the diagonal germ isomorphism
(`isIso_germ_diagLift`), the comparison `comparisonUpperStarUpperStarIso` of pullbacks, and the
unit isomorphism of the comparison adjunction over `U.cover t₀`
(`isIso_comparisonAdjunction_unit`), with the global sections of the étale pullback `p^* B₀`;
these are in bijection with the stalk at the base point (`U.bijective_sectionsGerm_upperStar`,
`Etale.upperStarCompSheafFiberIso`). The stalk is finite (a finitely generated module over a
finite ring), so a surjection between sets of equal finite cardinality is bijective.

Transport: write the given section as the pullback of a finite étale section along the morphism
`a` matching the base point with `w` (injectivity from bijectivity). Evaluating at the
transported point evaluates the same finite étale section at `(U.pt t₀ ≫ (U.transport γ).inv) ≫ a`,
which is the point `g • w` of the fibre (`U.transport_fiber`, `U.transport_trans`,
`PreGaloisCategory.toAut_hom_app_apply`); the action on germs is `galoisRep_germ_finiteEtale`.
