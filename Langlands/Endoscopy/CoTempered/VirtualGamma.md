# Gamma quotients of virtual parameters

`Langlands.Endoscopy.CoTempered.VirtualGammaStatement` is the local factor calculation for the virtual identity of AGIKMS, Lemma 7.1.1, pp. 119–120. It applies to general L-representations, including non-tempered ones.

Let $F$ be a p-adic field and $E$ an extension in the common closure. Assume `Parameter.SumGammaStatement`, the product formula on block-diagonal sums, and complete reducibility over $\mathbb C$ of the full $W_E\times\mathrm{SL}_2(\mathbb C)$ action of each L-representation for this extension. Complete reducibility here concerns the entire action. Pointwise semisimplicity on the Weil subgroup is one of the defining conditions of `LRep`.

Take $\phi,\rho$ of degree $n$ and $\phi',\rho'$ of degree $m$, and assume
$$
\chi_\phi-\chi_{\phi'}=\chi_\rho-\chi_{\rho'}
$$
on the full Langlands group. For any fixed L-representation $\delta$, additive character $\psi$ and Haar measure $\mu$, `tensorGammaRatio` denotes
$$
R(\phi,\rho)(w)=\frac{\gamma(w,\delta\otimes\phi,\psi,\mu)}{\gamma(w,\delta\otimes\rho,\psi,\mu)}
$$
with `Parameter.normalizedGamma` for both factors. Then $R(\phi,\rho)$ and $R(\phi',\rho')$ agree on a punctured neighborhood of every $z\in\mathbb C$. If $m=0$, the first quotient equals one on a punctured neighborhood of $z$.

The application takes $z=0$ and $\delta$ equal to the associated L-representation of the conjugated GL parameter. The same GL factor occurs on both sides. No parity, irreducibility, or self-duality condition on it enters the calculation. No claim is made about division at a pole or zero itself.
