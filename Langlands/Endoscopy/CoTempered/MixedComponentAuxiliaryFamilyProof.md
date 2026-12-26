# Proof of the marked member and expansion with component-tempered input

The theorem `mixedComponentAuxiliaryFamilyOfSource` proves `MixedComponentAuxiliary.FamilyOfSource`, the part of case (c) of AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–137, that comes after a rule for choosing standard data from the inducing parameter has been supplied. It keeps the selected input, the equalities identifying its factors and multisegment, and the predicate $Q$ on the chosen data, so that, for example, the coordinates of an ordered product remain available for the Jacquet calculation.

## The inducing parameter and the selection

`JacquetBasisA` records that its Weil family is trivial on the Deligne $\mathrm{SL}_2$ (field `second`). The private lemma `auxiliaryTrivial` transports this triviality to the prescribed family $\rho$ along the hypotheses `H.m = c.X.dim` and `HEq H.ρ ρ`.

Apply `MixedInducingStatement` to the chain in case (c), the pair `P` of smaller presentations, the presentation `L.presents K P.p.residual` of the class of the smaller residual key, the family $\rho$ with this triviality, and the catalog trace hypothesis. This gives an A-representation $\psi$ in the original Weil coordinates whose trace agrees with a representative of the class of `P.p.residual`, a block-diagonal presentation of $\psi$, and an A-representation $A$ simultaneously conjugate to
$$
\rho_1\boxtimes S_{d-1}\boxtimes S_2 .
$$

The selection hypothesis applied to $\psi$ and its trace gives a selected occurrence and a `MixedMember.Input` $J$ with `J.dim = c.X.dim`, `HEq J.ρ ρ`, `J.ψ = ψ` and $Q$. The theorem `mixedMember` (statement `MixedMemberStatement`) applied to this input gives a summand over the occurrence, star data $X$ with key data and a marking, the operator of the one-block induction, the equalities of the factors and of the marked multisegment with those of $J$, the preservation of the residual member, its generator, the ordinary key and occurrence and the marked label, and `StarAt` for every diagram with the given paired map. These are all the conjuncts of the conclusion except the factor expansion.

## The factor expansion

It remains to give a `MixedGamma.Expansion c.X C X` whose mixed block is simultaneously conjugate to $\rho_1\boxtimes S_{d-1}\boxtimes S_2$.

The definition `JacquetBasisA.toLine` in [MixedPrepared](MixedPrepared.md) builds the line data `JacquetGamma.Line` for every `JacquetGamma.Family` whose GL model, dimensions and Weil family are those of `JacquetBasisA`. It takes the Weil basis $\sigma$, its triviality on $\mathrm{SL}_2$, the temperedness of $\sigma$ and of $\rho_1$, and the irreducibility of $\sigma$ and of the line representation from `JacquetBasisA`. The conjugation and self-duality fields follow by a case split on the quadratic lift `c.X.D.factors.lift`. The label condition is `initialWeilMatch` (statement `InitialWeilMatchStatement`), applied to the two singleton constituent multisets: it translates the equality of labels into the existence of an invertible intertwiner.

Apply `MixedModelsStatement` with its four premises: the hypothesis `SimConjCancelStatement`, the theorem `directSumL` (statement `DirectSumLStatement`), the hypothesis `StarShapeStatement` and the theorem `mixedStandard` (statement `MixedStandardStatement`). Its data are the member input $J$, the star data $X$ with `X.factors = J.factors`, the presentation of the original residual class, and `J.dim = c.X.dim`. Destructuring $J$ and substituting `J.dim = c.X.dim`, `J.ρ = ρ` and `J.ψ = ψ` identifies its arguments with those obtained above. It is then applied to the triviality of $\rho$, the trace hypothesis on the original blocks, the fields `infinitesimal`, `τ`, `first` and `gl` of `JacquetBasisA`, the line data from `JacquetBasisA.toLine`, the block-diagonal presentation of $\psi$, and $A$ with its simultaneous conjugacy. This gives `MixedGamma.Models c.X C X` whose mixed block has the dimension and the representation of $A$.

Finally `mixedExpansion` (statement `MixedExpansionStatement`), with the hypothesis `InitialTensorStatement` and the theorems `weilSpectrumStatement_holds`, `jacquetBlock` and `segmentZeta`, turns these models into an expansion `E` with `E.k` equal to the dimension of the models' mixed block and `E.A` heterogeneously equal to that block. Substituting the dimension and the block transports the simultaneous conjugacy of $A$ to `E.A`, which is the last conjunct.
