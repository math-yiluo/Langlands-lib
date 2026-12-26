# Fixed splitting degree for diagonal twists

For an unramified quotient $\pi$ of a local field $F$ of characteristic $p$ with finite target $\Gamma$, let $n>0$ be divisible by $|\Gamma|$ and prime to $p$. The construction in `DiagonalTwist.exists_fixedDegree` realizes a diagonal twist over the residue fields of $F$ and an unramified extension of degree
$$c=\operatorname{splittingDegree}(n)=3n\varphi(n).$$
This auxiliary choice keeps the degree independent of the field size in applications of the transverse section bound. The factor $3$ ensures $c>2$ even when $n=1$.

First, `UnramifiedStage.covers_of_card_dvd` shows that any finite unramified stage $Q$ of degree divisible by $|\Gamma|$ contains the fixed field of the kernel of $\pi$. Take the compositum with a known covering stage. A single Frobenius lift for this compositum generates the two actions simultaneously, on $Q$ and through $\pi$. Its restriction to $Q$ has order $[Q:F]$ by surjectivity of Galois restriction. An automorphism acting trivially on $Q$ thus has a Frobenius exponent divisible by $[Q:F]$, so it acts trivially through $\pi$. Galois correspondence gives the claim.

Choose $Q$ of degree $c$ and take its unramified series description. Write $k,K$ for the residue fields and $q=|k|$. The equality $|K|=q^c$ recovers $[K:k]=c$ by injectivity of exponentiation with base $q>1$. Since $q$ is prime to $n$, Euler's theorem gives $n\mid |K|-1$. Together with $n\mid c$, this gives a diagonal pencil by `DiagonalPencil.nonempty`. The multiplier generates the group of $n$th roots of unity and has order $n$. Send it to the image of the chosen Frobenius lift in $\Gamma$. Its image has order dividing $n$, so powers define a well-defined homomorphism, as required for the twist.
