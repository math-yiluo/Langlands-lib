# Connected components and outer automorphisms

`AutomorphismIndicesStatement` compares the automorphism groups of Kottwitz–Shelstad, *Foundations of twisted endoscopy*, pp. 18–19, with the component order of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue II*, VI.5.1 p. 693 and the barred order of VI.6.2 pp. 706–707. It assumes [global elliptic data](Global.md), `IsReductiveModel` for the ambient matrix group and [a diagonal Cartan](Outer.md) for the endoscopic dual.

In the [central notation](Geometry.md) put $A=\mathrm{Aut}_{\widehat G}(H)$, $O=\mathrm{Out}_G(H)$, $A_0=\ker(A\to O)$, $Z=Z(\widehat G)$, $U=Z^\Gamma$, $Z_1=Z\cap\widehat H$ and $C=Z\cap A$. Write $R=\widehat H U^0$ and $B=\widehat H U$. For $z\in Z$ the first assertion is the equivalence
\[
 z\in C\quad\Longleftrightarrow\quad xzx^{-1}z^{-1}\in\widehat H
 \text{ for every }(x,w)\text{ in the endoscopic extension}.
\]
Thus `centralQuotient`, the quotient of $C$ by the kernel of $C\to A/\widehat H$, represents the fixed cosets of $Z/Z_1$. The inverse image in $A$ of the identity component of $A/\widehat H$ is asserted to be $R$. For $c=|\pi_0|$ the component and index formulas are
\[
\begin{aligned}
 c(A/\widehat H)&=[A:R], & c(C/Z_1)&=[A_0:R],\\
 c(A/\widehat H)&=c(C/Z_1)|O|, & c(A/\widehat H)&=[B:R]\,[A:B],\\
 [A:B]&=[A_0:B]\,|O|.
\end{aligned}
\]
The statement includes positivity of both component orders, $[A:B]$ and $[A_0:B]$, and finiteness of $O$. These identities distinguish the changes of index in the chains $R\subseteq A_0\subseteq A$ and $R\subseteq B\subseteq A_0\subseteq A$. In particular the extra factor `centralDefect` is $[A_0:B]$. In the central description $A_0=\widehat H C$ of [the outer kernel](../../Endoscopy/Data/Out.md), it measures the failure of fixed central cosets to have fixed representatives.
