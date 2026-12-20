# Comparing the two actions on the diagonal submodule

`MixedTransitionStatement` isolates the operator comparison in the proof of Proposition 4.5.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 94–96. In the case of one mixed block, the signed Aubert action has scalars $r$ and $\beta$ on the diagonal and mixed terms. Here $r$ is the **sign** for the tempered diagonal parameter. The statement works with arbitrary scalars with $\beta\ne 0$.

Take a nonsplit sequence of complex representations
$$0\longrightarrow\delta\xrightarrow{j} I\xrightarrow{q}\pi\longrightarrow 0.$$
On the Aubert side, $\delta$ represents the term with the mixed block replaced by the swap of its diagonal restriction. The quotient $\pi$ represents the swapped mixed parameter. A signed twisted operator $D$ on $I$ satisfies $Dj=rjS$ and $qD=\beta A q$ for specified linear automorphisms $S,A$, with $S$ intertwining the twist on $\delta$.

There are normalized families $R(z)$ and $L(z)$ on the middle and diagonal terms in fixed vector spaces. All their matrix coefficients against algebraic linear forms are analytic at zero, $R(0)$ intertwines the same twist as $D$, $qR(0)=Aq$, and $L(0)=S$. Assume functoriality after restoring the scalar normalizations. For every $x$ the identity
$$a(z)R(z)jx=b(z)jL(z)x$$
holds on a punctured neighborhood of zero, with $a$ nonzero there.

Then $b/a$ extends holomorphically to zero with value $r/\beta$ and $R(0)j=(r/\beta)jS$. Indeed a coefficient of $jL(0)x$ that is nonzero allows one to divide analytic functions. Such a coefficient exists since the sequence cannot split. If the extended value were different from $r/\beta$, the difference $\beta R(0)-D$ would have image in the kernel and restrict there to a nonzero multiple of $S$. Untwisting this difference and rescaling would give an equivariant retraction.

The statement leaves the construction of the nonsplit dual sequence, the signed action, the holomorphic normalized families and the identification of $b/a$ with the modified gamma quotient to the application. It requires no assertion about semisimplicity of the middle term.
