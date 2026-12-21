# The Jacquet word ending at the mixed head

`MixedStringStatement` is an auxiliary calculation for the passage to the smaller inducing member in AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, p. 132. It concerns the multiplicities in semisimplified Jacquet modules. It makes no assertion about the existence of an embedding.

Write $d=2x+1$, $t=2y+1$, and let $m$ be the multiplicity at $d$. Assume case (4c) and the vanishing of the full derivative at $d$. Use the spectrum and the standard induction $L$ of `MixedTail.Data`, with the full derivative criterion. Let $\pi$ be the tempered tail in the order $m-1$ derivative, and suppose $\tau$ is obtained from $\pi$ by successively taking the full derivatives at $d+2,\ldots,t$. At $t=d$ this means $\tau=\pi$.

`MixedString.Data` requires that in the initial standard induction the constituents other than the designated standard quotient belong to the tempered spectrum and have multiplicity one for each higher block on the string. At each higher length it requires the cuspidal derivative identities, the top packet comparison at block multiplicity one and the vanishing of the second derivative at that multiplicity.

For any constituent $u$ of $L[\tau]$ outside the tempered spectrum, the entire undivided Jacquet word on the original tempered member equals $(m-1)![u]$. Its first $m-1$ operators are at $d$ and the rest run once through $d+2,\ldots,t$. Given an Aubert permutation intertwining these operators with the negative operators, the corresponding negative word on the inverse image of the original member is $(m-1)!$ times the inverse image of $u$. The existence of such a final constituent is a separate standard module input.
