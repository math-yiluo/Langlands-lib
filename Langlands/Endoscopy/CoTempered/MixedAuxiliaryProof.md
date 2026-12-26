# Proof of the marked member and the mixed factor expansion

The theorem `mixedAuxiliary` proves `MixedAuxiliaryStatement`, the step of case (4c) in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–137, that constructs the marked member on the smaller mixed group and identifies the mixed block of its factor expansion. The module first proves a more general form, `MixedAuxiliary.OfSource`, in which the choice of the inducing occurrence and of the smaller standard data is a hypothesis. The theorem `mixedAuxiliary` then supplies this choice by `mixedSource`, the proof of `MixedSourceStatement`.

**The intermediate statement.** `MixedAuxiliary.OfSource` has the hypotheses of `MixedAuxiliaryStatement` that do not concern the choice of the inducing occurrence. These are the inducing parameter, tensor model, cancellation, shape and initial tensor statements, the case data with `C.CaseC`, the pair `P` of smaller presentations with counts `N`, and the condition that `dual` fixes the labels of the original tempered support. They also include a cuspidal label `b` with `JacquetBasisA` on its line, the family `ρ` with the identifications of dimensions and representations, the two trace hypotheses and the selection input `I`. It drops local independence, `PacketInput`, the standard range, the block trace catalog, realization, the existence inputs, the degree condition on `b`, tempered membership at `d`, the vanishing hypothesis and the order data. In their place it takes a predicate `Q` on a selection `A` together with a `MixedMember.Input` `J` at the occurrence `A.occ`, and a supply rule. The rule says: for every Arthur parameter `ψ` of the smaller residual degree whose traces present the class of the smaller residual key, there are `A` and `J` with `J.dim = c.X.dim`, `J.ρ` equal to `ρ`, `J.ψ = ψ` and `Q A J`. The conclusion is that of `MixedAuxiliaryStatement` with such a `J` added, together with `Q A J`, the equality of the factors of the constructed `StarData` with `J.factors`, and the equality of the multisegment `mark.hnt.m₀` with `J.m`. A further condition on the chosen data, for example on the coordinates of the ordered negative product, is thus retained in the conclusion.

**Triviality on `SL₂`.** The private lemma `auxiliaryTrivial` transports a family of Weil representations that is trivial on the factor `SL₂` along an equality of dimension functions and a heterogeneous equality of families. In `mixedAuxiliaryOfSource` it carries the field `H.second` of `JacquetBasisA` along `H.m = c.X.dim` and `H.ρ = ρ`. So every `ρ b` is trivial on `SL₂`.

**The inducing parameter.** `MixedInducingStatement` is applied to the pair `P`, the block-trace presentation `L.presents K P.p.residual` of the smaller residual key, the family `ρ` with this triviality and the trace hypothesis on the catalog blocks. It gives an Arthur parameter `ψ` of degree `P.p.residual.G.degree` on the Weil group of the original factors, and the identification of its traces with the class of the smaller residual key. It also gives a block-diagonal presentation of `ψ` by the blocks `arthurBlock (ρ b) 1 l` for the positive lengths `(b, l)` of `MixedGamma.base C` and `arthurBlock (ρ C.ρ) 2 (d - 1)`. Finally it gives an A-representation `A` of some degree `n` that is simultaneously conjugate to `arthurBlock (ρ C.ρ) (d - 1) 2`, that is, to
$$
\rho_1\boxtimes S_{d-1}\boxtimes S_2 .
$$

**The member.** The supply rule applied to `ψ` and its trace identification gives a selection `A` and an input `J` with `J.dim = c.X.dim`, `J.ρ` equal to `ρ`, `J.ψ = ψ` and `Q A J`. `mixedMember`, the proof of `MixedMemberStatement`, applied to `J`, `dual` and the condition on the original tempered labels, gives the remaining data. These are a summand `s` over `A.occ`, a `StarData` `X` with key data `T`, marked data `mark` and a paired map `paired`. It also gives these properties:

- `X.factors = J.factors` and `mark.hnt.m₀ = J.m`;
- `X.residual = c.X.D.residual`, and `X.eτ` equals `c.X.D.eτ`;
- `mark.ρ = c.mark.ρ`, and the ordinary key and occurrence of `mark` are those of `c.mark`;
- `paired` is the self-map of the block operator of `P.p` for the full flip at `A.occ`;
- `StarAt` holds for every `StarMaps` whose paired component is `paired`.

These give every conjunct of the conclusion except the factor expansion.

**The tensor models.** `MixedModelsStatement` is applied to `SimConjCancelStatement`, to `directSumL` (the proof of `DirectSumLStatement`), to `StarShapeStatement` and to `mixedStandard` (the proof of `MixedStandardStatement`). Its further arguments are `J`, the data `X` with `X.factors = J.factors`, the presentation `L.presents K c.pres.residual` of the original residual key and `J.dim = c.X.dim`. After the equalities `J.dim = c.X.dim`, `J.ρ = ρ` and `J.ψ = ψ` are substituted, the remaining hypotheses are supplied in this order:

- the triviality of `ρ` on `SL₂` from `auxiliaryTrivial`;
- the trace hypothesis on the original blocks;
- the fields `infinitesimal`, `τ`, `first` and `gl` of `H`;
- the line comparison described below;
- the block-diagonal presentation of `ψ`;
- the representation `A` with its simultaneous conjugacy.

The result is `M : MixedGamma.Models c.X C X` with `M.k = n` and `M.A` equal to `A`.

The line comparison asks for a `JacquetGamma.Line G c.X.block C.ρ` for every `JacquetGamma.Family` `G` of the original factors with ordinary blocks `MixedGamma.extendC C J.Δ`, `G.τ = H.τ`, `G.m = c.X.dim` and `G.ρ` equal to `ρ`. Through `H.m = c.X.dim` and `H.ρ = ρ` this means `G.m = H.m` and `G.ρ = H.ρ`. The proof now applies `JacquetBasisA.toLine` from `MixedPrepared` to `H`, `G` and these identifications. The Weil representation is `H.σ`. Triviality on `SL₂`, temperedness and irreducibility are fields of `H` and of its line `H.line`. The conjugation relation and the two conjugate self-duality assertions are those of `H` and `H.line`, obtained by splitting on the quadratic lift `c.X.D.factors.lift`. The label criterion is `initialWeilMatch`, the proof of `InitialWeilMatchStatement`. It is applied to the singleton constituent multisets `H.label` of `H.σ` and `H.line.target` of `ρ C.ρ`, and it identifies the existence of an invertible intertwiner on the Weil group with the equality `c.X.block = C.ρ`.

**The expansion.** `mixedExpansion`, the proof of `MixedExpansionStatement`, takes `InitialTensorStatement`, `WeilSpectrumProof.weilSpectrumStatement_holds`, `jacquetBlock` and `segmentZeta`. Applied to `M`, it gives `E : MixedGamma.Expansion c.X C X` with `E.k = M.k` and `E.A` equal to `M.A`. Hence `E.k = n` and `E.A = A`, and the simultaneous conjugacy of `A` with $\rho_1\boxtimes S_{d-1}\boxtimes S_2$ is the asserted conjugacy for the expansion.

**The theorem `mixedAuxiliary`.** It applies `mixedAuxiliaryOfSource` with the predicate that always holds. The supply rule comes from `mixedSource`, applied to local independence, `PacketInput`, the standard range, the block trace catalog, realization, the existence inputs, `b` with its degree, `ρ`, `I`, the identification of the diagonal group, tempered membership, the vanishing hypothesis and the order data. For the given `ψ` it yields `A` and `J` with the three equalities of the supply rule. The conclusion of `MixedAuxiliaryStatement` is obtained by forgetting `J`, the predicate and the two equalities of factors and multisegment.
