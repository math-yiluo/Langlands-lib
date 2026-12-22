# Global vanishing for the global rigid band

`Langlands.Endoscopy.Rigid.Global.GlobalVanishingStatement` states Proposition
3.4.6 on p. 35 of T. Kaletha, *Global rigid inner forms and multiplicities
of discrete automorphic representations*, `kaletha-global-rigid-inner-forms-2018`,
PDF SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`.

Let $F$ be a number field and let $\dot V$ be encoded by embeddings of
$\bar F$ into the algebraic closures of the completions. Assume an exhaustive
[tower](Band.md) of levels [admissible](Admissible.md) for these lifts.
The assertion is
$$H^1_{\mathrm{cts}}(\operatorname{Gal}(\bar F/F),P_{\dot V}(\bar F))=0.$$

In `GlobalBandH1Vanishes` the absolute Galois group carries its Krull
topology and the [geometric points](Band.md) carry the inverse limit
topology from the discrete groups at finite levels. For every continuous
map $c$ with $c(\sigma\tau)=c(\sigma)\sigma(c(\tau))$ the conclusion
requires one global point $p$ such that $c(\sigma)=p^{-1}\sigma(p)$ for
all $\sigma$. At a character $\phi$ the action evaluates as
$(\sigma p)(\phi)=\sigma(p(\sigma^{-1}\phi))$. The assertion includes
the full global group and makes no local triviality assumption. This
module gives the statement only.
