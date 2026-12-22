# Finiteness of nilpotent orbits for the full signed fixed group

Let $E$ be a nonarchimedean local field of characteristic zero, finite over a field $F$ of characteristic zero. Let $\sigma$ be an $F$-automorphism of $E$ with $\sigma^2=1$. Let a group $H$ act on a set $T$ with an injective map $i$ to the $n$ by $n$ matrices over $E$, with signed skew image. Suppose $i$ intertwines the action with conjugation through a homomorphism $\iota:H\to\mathrm{GL}_n(E)$ whose image contains every fixed point of the signed twist.

`SignedFiniteStatement` says that the sets $H\cdot v$ for which $i(v)$ is nilpotent take only finitely many values. It applies in particular to the nilpotent cone used for `SignedExpansionStatement`. The hypotheses do not require $i$ to exhaust the skew space or $\iota$ to be injective.

The argument is a consequence of the skew triple construction and the semilinear string basis method of `StringFrame.sesqui`. The signed form is Hermitian or skew-Hermitian for $\sigma$. Finite square classes of $E$ bound the choices of normalized pairings in a string, since for $\sigma(c)=\pm c$ and $a=t^2c$ one has $(\sigma(t)tc)^2=\pm\sigma(a)a$. The resulting pair of Gram matrices takes finitely many values and equality gives a conjugating isometry.
