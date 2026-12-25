# Valuations of norms of pure tensors and of insertions

The theorem `torusValuations` proves `TorusValuationsStatement`. The
proof rests on one computation on pure tensors and treats each of the
three conclusions by a separate private lemma.

**Pure tensors.** `valuation_pure_zero` shows that if the idèle exponent
of $x$ at a finite place $w$ of $E$ is trivial, then
`TorusNorm.valuation D w` vanishes on $x\otimes d$. Indeed
`TorusNorm.exponent w` sends the idèle factor to zero, and the value of
`TorusNorm.valuation` on $x\otimes d$ is that exponent times $d$.

**Norms with trivial selected exponents.** `norm_outside_zero` shows that
the whole tuple `TorusNorm.outsideValues D V` vanishes on the group norm
of $x\otimes d$ as soon as $x$ has trivial exponent at every place $w$
with `TorusNorm.Outside V w`. The group norm is the sum over
$\sigma\in\operatorname{Gal}(E/F)$ of $\sigma x\otimes\sigma d$. By
`valued_ideleCoordinate_relativeIdeleAut`, the valuation of the
coordinate of $\sigma x$ at $w$ equals that of $x$ at the transported
place `finitePlaceEquiv σ w`. By
`IdeleGaloisDescentProof.finitePlaceEquiv_under` the transported place
lies over the same place of $F$ as $w$, so it is selected as well. Thus
each summand vanishes by `valuation_pure_zero`.

**Local constancy.** `norm_outside_constant` proves the first conclusion.
The subgroup `sUnitIdeles E ∅` consists of the idèles that are units of
the completed integers at every finite place, and it is open by
`isOpen_sUnitIdeles`. For a fixed idèle $x$, the set of $y$ with
$y/x$ in this subgroup is an open neighborhood of $x$. For such $y$,
`mem_sUnitIdeles_iff` gives trivial exponents of $y/x$ at all finite
places, so `norm_outside_zero` applies to $(y/x)\otimes d$. In the
additive notation of the tensor model $(y/x)\otimes d$ equals
$y\otimes d-x\otimes d$. The group norm and `outsideValues` are
additive, so the tuples at $y$ and at $x$ agree. The neighborhood is the
same for every coordinate of the tuple, which is why local constancy
holds for the entire, possibly infinite, tuple.
`IsLocallyConstant.iff_exists_open` concludes.

**Approximation errors.** `away_outside_zero` proves the second
conclusion. Suppose `TorusNorm.away V S x`. At a selected place in $S$
the coordinate of $x$ is one. At a selected place outside $S$ the
coordinate is a unit of the completed integers, whose valuation is one by
`HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one`.
Both give trivial exponents, and `norm_outside_zero` applies.

**Insertions above $V$.** `insert_outside_zero` proves the third
conclusion. Let `P : FullPlace M` with `P.v ∈ V`. A selected place $w$
lies over a place outside $V$, while `P.w` lies over `P.v` by
`finitePlacesAbove_under`, so $w\neq$ `P.w`. The inserted tensor is the
image of `y` under `P.inclusion ⊗ₘ 𝟙 D`. By `TensorProduct.inductionOn`
it suffices to treat a pure tensor $a\otimes d$. By
`Representation.IntertwiningMap.tensor_apply` its image is the pure
tensor $x\otimes d$, where $x$ is the idèle obtained by
`IdeleGroup.ofAdicCompletion` from the local unit `P.q.hom.hom a` at
`P.w`. Its coordinate at $w\neq$ `P.w` is one by
`ideleCoordinate_ofAdicCompletion_of_ne`, so `valuation_pure_zero`
gives zero. This lemma is elaborated with the heartbeat limit raised to
600000.
