# Global vanishing of continuous $H^1$ for the global rigid band: proof

Module `Langlands.Endoscopy.Rigid.Global.GlobalVanishingProof`.

Source: T. Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, §3.4, Proposition 3.4.6 and its
proof (pp. 35–36): $H^1(\Gamma, P_{\dot V}(\bar F)) = 0$.

The theorem `globalVanishingStatement : GlobalVanishingStatement` proves the statement
`Langlands.Endoscopy.Rigid.Global.GlobalVanishingStatement` of
[GlobalVanishingStatement](GlobalVanishingStatement.md): for every number field $F$, every
choice of embeddings `ι` and every tower `T` that is admissible for `ι`, every continuous
crossed homomorphism $c : \Gamma \to P_{\dot V}(\bar F)$ satisfies
$c(\sigma) = p^{-1}\cdot\sigma p$ for one $p$ in the inverse limit and all $\sigma$
(`GlobalBandH1Vanishes ι`).

## Proof

Admissibility of `T` gives, by `localVanishingStatement` (the proof of Kaletha's Proposition
3.4.5, `LocalVanishingStatement`, in
[LocalVanishingProof](LocalVanishingProof.md)), local vanishing
`LocalBandH1Vanishes ι v` at every place $v$, in particular at every finite place. Then
`globalBandH1Vanishes_of_localBandH1Vanishes` of
[GlobalVanishingLevel](GlobalVanishingLevel.md) gives `GlobalBandH1Vanishes ι`.

The route differs from Kaletha's. Kaletha uses the localization sequence, Proposition 3.4.5
and Poitou–Tate duality for the kernel of localization at each finite level, and then shows
that the resulting direct limit vanishes, treating the real places separately. Here only local
vanishing at the finite places is used, together with:

- the reduction to finite levels by compactness of the band
  ([GlobalVanishingReduction](GlobalVanishingReduction.md));
- an explicit presentation of the character groups by free coordinates
  ([GlobalFreeCharacters](GlobalFreeCharacters.md)), whose dual is coinduced
  ([GlobalVanishingDual](GlobalVanishingDual.md), [CoinducedCocycle](CoinducedCocycle.md));
- the Chebotarev density theorem, to show that the induced crossed homomorphism is trivial on
  the subgroup of the level;
- the action of complex conjugation on roots of unity, to handle the kernel of the presentation
  at the real places after passing to a level whose exponent is four times larger.
