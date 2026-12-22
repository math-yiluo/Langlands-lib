# Local vanishing for the global rigid band

`Langlands.Endoscopy.Rigid.Global.LocalVanishingStatement` states Proposition
3.4.5 on p. 35 of T. Kaletha, *Global rigid inner forms and multiplicities
of discrete automorphic representations*, `kaletha-global-rigid-inner-forms-2018`,
PDF SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`.

Let $F$ be a number field. Choose embeddings $\bar F\to\overline{F_v}$ at
all places, encoding $\dot V$, and an exhaustive [tower](Band.md) whose
stages are [admissible](Admissible.md) for these lifts. Then for every
place $v$, including the archimedean places,
$$H^1_{\mathrm{cts}}(\Gamma_v,P_{\dot V}(\overline{F_v}))=0.$$
The tower records the hypotheses on the lifts. The [band](Band.md) itself
is formed over all indices, with the inverse limit topology.

The conclusion uses [LocalBandH1Vanishes](LocalizationIndependenceStatement.md).
It asks for a single $p\in P_{\dot V}(\bar F)$ with
$c(\sigma)=p^{-1}\operatorname{decomp}_v(\sigma)(p)$ for every $\sigma$,
given any continuous crossed homomorphism $c$ for this action.

To compare these coordinates with the displayed formula, the [topological
isomorphism](GeometricLocalization.md) `extendBand` applies the chosen
embedding to each character value. The lemma `extendBand_smul_eval` proves
that the transported action has value
$\sigma(x(\operatorname{decomp}_v(\sigma)^{-1}\phi))$ at every finite-level
character $\phi$, for $x$ the transported point. This follows from the
defining equation of the decomposition map applied to the character value.
Thus the change of coordinates preserves continuous cocycles and coboundaries.
The vanishing assertion is stated here without proof.
