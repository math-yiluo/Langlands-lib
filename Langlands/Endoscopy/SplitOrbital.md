# Orbital integrals for the exchange of two factors

Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, pp. 5–6, fixes a projection at a split place and the signed involution in (1.0.1)–(1.0.2). The following quotient calculation is derived from the general exchange in `Langlands.Endoscopy.SplitTwist`. In the split general linear example the isomorphism between factors is the signed inverse transpose.

Let $\tau:H\simeq G$ be an isomorphism of topological groups. Write $\theta(x,y)=(\tau y,\tau^{-1}x)$, $\delta=(d,e)$ and $D=d\tau(e)$. Let $C$ be the twisted centralizer of $\delta$ and $Z$ the centralizer of $D$. The map
$$ (x,y)\longmapsto (x,x^{-1}d\tau(y)) $$
is a homeomorphism. Left multiplication by an element of $C$ becomes left multiplication by its first component on the first factor alone. The projection $C\simeq Z$ thus gives `quotientChart` from $C\backslash(G\times H)$ to $(Z\backslash G)\times G$. Openness follows from the open quotient maps and the ambient homeomorphism. Injectivity follows by lifting the difference of the first conjugators to $C$.

In coordinates $([x],a)$ the twisted conjugate has first component $a$ and norm $x^{-1}Dx$, so its second component is $\tau^{-1}(a^{-1}x^{-1}Dx)$. The theorem `orbitalIntegral_fibre` changes variables and applies Fubini. It identifies the twisted orbital integral with the ordinary orbital integral at $D$ of
$$ g\longmapsto\int_G f(a,\tau^{-1}(a^{-1}g))\,d\mu(a). $$
The group $G$ is second countable, and $G$ and the two quotients carry Borel measurable spaces. The ordinary quotient measure and $\mu$ are s-finite. The inverse chart must transport their product to the twisted quotient measure, and the descended twisted orbit function must be integrable for that measure. No discriminants or transfer factors enter this identity.
