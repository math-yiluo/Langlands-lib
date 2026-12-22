# The kernel in the dual cohomology sequence

`Langlands.Stabilization.Descent.TamagawaRestrictionStatement` gives the
kernel calculation and index on p. 913 of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VII.7.14, for the homomorphism
(2) on p. 911.

Use `TwistedElliptic.CoeffComplex` and write the character groups
multiplicatively. The initial terms `D.A` and `R.A` are trivial, so
`H0` here computes the continuous two-term group denoted \(H^{1,0}\)
in the book. The map `φ` models the vertical map in the diagram
\[
\begin{array}{ccc}
 X^*((1-\theta)S)&\longrightarrow& X^*(S)\\
 \downarrow &&\downarrow\\
 X^*((1-\theta)S)&\longrightarrow& X^*(S_{\rm sc}).
\end{array}
\]
The left map `φ.b` is bijective. The upper arrow `D.g` is injective
by the exact character sequence for \(S^\theta\). The source complex
has discrete action, so the orbit map of every character is locally
constant.

`Tamagawa.quotientAction` acts on the cokernel of `D.g`.
Its `fixedQuotient` models \(X^*(S^\theta)^{\Gamma_F}\), allowing
\(S^\theta\) to be disconnected. The `fixedKernel` of the right
vertical arrow models \(X^*(G)^{\Gamma_F}\). `restrictFixed` sends
these characters to their classes in the fixed quotient.

The assertion identifies `D.H0` with the fixed quotient via the last
coordinate of a cocycle. Under this isomorphism the kernel of `φ.onH0`
is the image of `restrictFixed`. Consequently
\[
 [R.H^0:\operatorname{im}(\varphi_*)]\,
 [(\operatorname{coker}D.g)^\Gamma:\operatorname{im}(\mathrm{res})]
 = |R.H^0|.
\]
Here `Nat.card` and subgroup index take value zero for infinite
cardinalities. In the application the target is finite by (3).
This computation does not require the identification (3) or the
duality equating the first index with \(d(I_\star,G)\).
