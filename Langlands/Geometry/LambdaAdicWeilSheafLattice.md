# The lattice step for the Weil sheaf of a lisse reduction system

The module `Langlands.Geometry.LambdaAdicWeilSheafLattice` proves
`Langlands.Geometry.LambdaAdicWeilSheaf.FibreLatticeStatement` (stated in
`Langlands.Geometry.LambdaAdicWeilSheafInputs`) as the theorem `fibreLattice`. All declarations
are in the namespace `Langlands.Geometry.LambdaAdicWeilSheaf`.

## The statement

Let \(k\) be a finite field and \(X_0\) a separated scheme of finite type over \(k\). Let
\(\mathcal O\) be a complete discrete valuation ring of characteristic zero with finite residue
field of characteristic \(\ell \ne\) `ringChar k`, with fraction field \(K\) and a coefficient
presentation `P`. Let `D` be realization data over \(\bar k\) = `AlgebraicClosure k` and `L` a
lisse reduction system on \(X_0\). Write `S = fibreSystem X₀ D L` for its pullback to the
geometric fibre \(\bar X\) = `geometricFibre k X₀`. Then there is an \(\ell\)-adic sheaf
\(F_0\) on \(\bar X\) such that:

- \(F_0\) is lisse (`IsAdicLisseSheaf`);
- its module over \(\underline{\overline{\mathbb Q}}_\ell\) is constructible
  (`IsConstructibleModuleObject`);
- the realization `(D.realize (geometricFibre k X₀)).obj S` is isomorphic to
  `adicDerivedCarrier k X₀ F₀ hc`, the module of \(F_0\) placed in degree zero, in the bounded
  constructible category.

## Declarations

- `adicDerivedLattice` (local instance): the derived categories of module objects on the
  pro-étale site are the localizations `HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2}`,
  the choice made by the local instance of `Langlands.Geometry.LambdaAdicRealization`.
- `isAdicLisseSheaf_of_isLocallyFree`: an \(\ell\)-adic sheaf \(F\) whose module
  `(adicSheafEquivCondensedMod ℓ X).functor.obj F` over `rationalRing ℓ X` is locally free
  is lisse.
- `isLocallyFree_extendScalars_obj a h`: for a monoid morphism `a : Λ ⟶ Λ'` of commutative
  condensed rings, extension of scalars along `coefficientMap a X` preserves local freeness.
- `exists_isAdicLisseSheaf_iso_realize_of_isLocallyFree D X S hM`: for realization data `D`
  over a field \(\Omega\), a separated finite-type \(\Omega\)-scheme `X` and a lisse system `S`
  on it, if the integral limit `(integralLimit P X.base.left).obj S.obj` is locally free, then
  the realization of `S` is isomorphic to a lisse \(\ell\)-adic sheaf with constructible module,
  placed in degree zero.
- `fibreLattice : FibreLatticeStatement.{u}`.

## Proofs

**Lisse from locally free.** By `ProEtale.isLocallyFree_iff`, local freeness gives a pro-étale
cover \(\mathcal U\) such that on each member \(f_i\) the pulled-back module is isomorphic to
a finite biproduct of copies of the regular module. The equivalence
`adicSheafEquivCondensedMod` commutes with pullback (`adicUpperStarCompCondensedModIso`).
It preserves biproducts and sends the unit \(\ell\)-adic sheaf to the regular module
(`adicSheafEquivCondensedModUnitIso`). Hence on each member the pullback of \(F\) is isomorphic
to a finite biproduct of unit sheaves, after taking a preimage under the fully faithful functor
of the equivalence. The covering presieve of \(\mathcal U\) then witnesses `IsAdicLisseSheaf F`.

**Extension of scalars.** Take the cover witnessing local freeness of \(M\). On each member
the pullback of \(M\) is free. Extension of scalars on the member sends the regular module to
the regular module (`Mod.extendScalarsObjRegularIso`) and is additive, so it
carries the free pullback to a free module. Extension of scalars commutes with pullback
(`ProEtale.CondensedRing.pullIso` of the `weil-conjectures` package), so this free module is
the pullback of the extended module.

**Realization in degree zero.** Let \(M\) be the integral limit and \(N\) its extension of
scalars along `rationalizationMap P X.base.left`, which is `coefficientMap P.condensedMap`. So
\(N\) is locally free by the previous step. Put \(F_0 = E^{-1}(N)\) for the equivalence
\(E\) = `adicSheafEquivCondensedMod ℓ X.base.left`. The counit identifies \(E(F_0)\) with \(N\),
so \(E(F_0)\) is locally free. Then \(F_0\) is lisse by the first step, and \(E(F_0)\) is
constructible by `ProEtale.IsLocallyFree.isConstructibleModuleObject`. The realization is
`ambientRealization`, the total left derived functor of extension of scalars applied to \(M\)
in degree zero. A locally free module is flat (`ProEtale.IsLocallyFree.flat`). So
`Functor.leftDerivedFunctorSingleFunctorIsoOfFlat` identifies the realization with \(N\) in
degree zero, and the counit identifies this with \(E(F_0)\) in degree zero. The bounded
constructible category is a full subcategory, so the isomorphism of derived objects lifts to it
(`ObjectProperty.fullyFaithfulι`).

**The statement.** For the data of `FibreLatticeStatement`, `fibreSystem X₀ D L` is a lisse
system on \(\bar X\), so its property is `IsLisseReductionSystem`. The integral limit of a lisse
reduction system is locally free
(`LambdaAdicRealization.isLocallyFree_integralLimit_of_isLisseReductionSystem`, module
`Langlands.Geometry.LambdaAdicIntegralLimitLisse`, using the hypothesis
`ℓ = ringChar (ResidueField 𝒪)`). Then `exists_isAdicLisseSheaf_iso_realize_of_isLocallyFree`
applies to `geometricFibre k X₀`. Its conclusion is the conclusion of the statement, since
`adicDerivedCarrier k X₀ F₀ hc` is by definition the module of \(F_0\) in degree zero.

## Mathematical origin

Bhatt and Scholze, *The pro-étale topology for schemes*
(`bhatt-scholze-2015-proetale-topology`): Lemma 6.8.2 describes \(\mathcal O_{E,X}\) as an
inverse limit and \(E_X\) as \(\mathcal O_{E,X}[\ell^{-1}]\). Proposition 6.8.4(1) identifies
lisse \(\mathcal O_{E,X}\)-modules with compatible systems of lisse reductions. Proposition
6.8.4(4) passes from a lisse \(\mathcal O_E\)-sheaf to the lisse \(E\)-sheaf obtained by
inverting \(\ell\). The proof here follows this route with coefficients extended to
\(\underline{\overline{\mathbb Q}}_\ell\). The flatness of the locally free integral limit
makes the derived extension of scalars an ordinary extension of scalars in degree zero.
[The pro-étale topology for schemes](https://arxiv.org/abs/1309.1198v2)
