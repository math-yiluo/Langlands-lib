# Proof of the inducing targets for twisted normalizer elements

The theorem `inducingTargets` proves `InducingTargetsStatement`. Let $X$ be an inducing parabolic for the Levi $M$, write $j=X.l\gg X.p:M\to G$ for its composite Levi embedding, let $\theta$ be a geometric twist and let $d$ lie in the twisted normalizer of the rational Levi image, so that $\tau=\operatorname{Int}(d)\circ\theta$ (the Library's `adjoint θ d`) maps `parabolicLeviRationalImage F X.p X.l` onto itself.

## Lifting the normalizer to the Levi

`IsGeometricTwist` supplies a scheme automorphism $t$ of $G$ whose adelic map is $\theta$. The element $d$ is rational, so `lift_normalizer` sets $u=t$ followed by `G.innerIso δ`, where $\delta$ is the rational point with image $d$; by `map_innerIso_hom` and `adjoint_apply` the adelic map of $u$ is $\tau$. The composite $f=j\gg u$ is a closed subgroup embedding, since $j$ is one (`closed`) and $u$ is an isomorphism.

The private lemma `range_le` compares subgroup functors through rational points. If every rational point of $M$ mapped by $f$ is also the image under $j$ of a rational point, then `range f ≤ range j`. The proof applies `SubgroupFunctor.range_le_of_dense_rationalPoints`, with `reductiveRationalPointDensity` for the connected reductive Levi, which is smooth and hence reduced. It transports between rational points and adelic points with `rational_map` and `rational_injective`. The normalizer equation gives this hypothesis in both directions, so `range f = range j`. `IsClosedSubgroup.sourceIsoOfRangeEq` then yields an automorphism $e$ of $M$ with $e\gg j=j\gg u$.

## The target parabolic and its chart

`parameterEquiv` is the real linear automorphism of the character parameters of $X.P$ given by `realWeylParameter X.l e.hom X.π`, with inverse given by $e^{-1}$. Mutual inverseness follows from `realWeylParameter_comp` and `realWeylParameter_id`.

The private lemma `target` builds $Y$ with `inducingSource`. It keeps the parabolic group $X.P$ and the radical group $X.U$, and it uses the parabolic embedding $X.p\gg u$, the radical inclusion $X.iU$, the Levi inclusion $e^{-1}\gg X.l$ and the retraction $X.\pi\gg e$. Its split component is $X.a\gg e$ and its root presentation is `(X.r.compAmbientIso u).leviIsoComp e.symm`. Its chart is $X.e$ followed by `parameterEquiv X e`. Common Iwasawa coverage (`HasCommonIwasawa`) supplies the compactness hypothesis for the new parabolic embedding. The closed immersion instances for $X.p\gg u$ and $X.iU\gg X.p\gg u$ come from `IsClosedSubgroup.comp_iso`.

The transport `X.Transport Y τ` has ambient isomorphism $u$, levi isomorphism $e$ and the identity on $X.P$ and $X.U$. Its fields are checked as follows.

- `adelic` is the identity for the adelic map of $u$ shown above.
- `mapP` and `mapU` hold by the category identities.
- `mapM` reduces to $X.l=e\gg e^{-1}\gg X.l$.
- In `compatible`, the Levi embeddings agree because $(e^{-1}\gg X.l)\gg X.p\gg u=e^{-1}\gg e\gg j=j$.
- The return chart change in `compatible` sends $x$ to $X.e^{-1}$ of `realWeylParameter (e.inv ≫ X.l) (𝟙 M) X.π` evaluated at the chart of $Y$ at $x$. That parameter map is the inverse of `parameterEquiv X e`, so the chart change is the identity and preserves volume.

## The radical image

For the last conjunct, write an adelic point as $\tau(y)$, using surjectivity of $\tau$. `TransferSquare.radical_mem` for this transport says that $\tau(y)$ lies in the adelic radical image of $Y$ exactly when $y$ lies in that of $X$. `Subgroup.mem_map_iff_mem` with injectivity of $\tau$ turns this into membership in the image under $\tau$ of the radical image of $X$.
