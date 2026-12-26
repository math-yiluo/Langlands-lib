# Local vanishing for the global rigid band

`Langlands.Endoscopy.Rigid.Global.localVanishingStatement` proves
[LocalVanishingStatement](LocalVanishingStatement.md), Proposition 3.4.5 on
p. 35 of T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, `kaletha-global-rigid-inner-forms-2018`, PDF
SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`:
for every number field $F$, every choice of lifts $\iota$ of the places, every
place $v$ and every continuous crossed homomorphism
$c:\Gamma_v\to P_{\dot V}(\bar F)$ for the action through
$\operatorname{decomp}_v$, there is $p\in P_{\dot V}(\bar F)$ with
$c(\sigma)=p^{-1}\operatorname{decomp}_v(\sigma)\,p$ for all $\sigma$.
The namespace is `Langlands.Endoscopy.Rigid.Global`.

## The theorem at one place

`localBandH1Vanishes v : LocalBandH1Vanishes ι v` holds for every place $v$,
archimedean or not. The proof needs no hypothesis on the lifts: the
admissible tower in `LocalVanishingStatement` is not used, and
`localVanishingStatement` applies `localBandH1Vanishes` at each place.

## Proof

Kaletha writes $H^1(\Gamma_v,P_{\dot V})$ as the inverse limit of the
finite-level groups $H^1(\Gamma_v,P_{E,\dot S_E,N})$. The Lean proof replaces
this identification by a compactness argument, in the manner of
`proj_surjective` in [FiniteFactorization](FiniteFactorization.md).

For an index $i$ let
$$X_i=\{p\in P_{\dot V}(\bar F)\mid \operatorname{proj}_i(c(\sigma))=
\operatorname{proj}_i(p)^{-1}\operatorname{decomp}_v(\sigma)\operatorname{proj}_i(p)
\text{ for all }\sigma\}.$$

- $X_i$ is closed: it is the preimage under the continuous map
  $\operatorname{proj}_i$ of a subset of the discrete group $P_i(\bar F)$.
- $X_i$ is nonempty: `exists_proj_eq_inv_mul_smul` of
  [LocalVanishingDuality](LocalVanishingDuality.md) gives a point of
  $P_i(\bar F)$ with the required property, and it lifts to $P_{\dot V}(\bar F)$
  by `proj_surjective`.
- $X_j\subseteq X_i$ for $i\le j$: apply the transition map, a homomorphism
  compatible with the Galois action (`transition_smul`), and use
  `proj_transition`. With `Index.common` the family is directed.

The band $P_{\dot V}(\bar F)$ is compact (the `CompactSpace` instance of
[Band](Band.md)). Mathlib's
`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed` gives a point
$p$ in every $X_i$. Two points of the band agree when all their projections
agree, so $c(\sigma)=p^{-1}\operatorname{decomp}_v(\sigma)\,p$.
