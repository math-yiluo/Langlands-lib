# Transport of twisted norms under changes of diagram

`Langlands.Endoscopy.TwistedTransferFactor.NormTransportStatement` states the transformation law for the [class image](Norm.md) under point automorphisms commuting with the twists and carrying one torus diagram to another. It specializes to the action of an element of the absolute Galois group on geometric points when the diagram transforms compatibly.

## The torus square

Let $N,M$ be norm charts on the same source and target. Denote their torus inclusions by $i,j$, add the chart as subscript, and write $e,e'$ for the two origins. For automorphisms $g$ of $G(K)$ and $h$ of $H(K)$, `CarriesDiagram N M g h` asks for group isomorphisms $s,r$ of the respective torus point groups from $N$ to $M$ with
\[
 r\xi_N=\xi_Ms,\qquad g(i_N(t))=x^{-1}i_M(s(t))x,\qquad h(j_N(v))=y^{-1}j_M(r(v))y.
\]
Use the same $x,y$ at the origins, allowing paired translation by a point $u$ of the source torus of $M$ and its quotient. In the notation $p^x=x^{-1}p\theta(x)$ on $G$ and the analogous notation with $\beta$ on $H$, the required identities are
\[
 g(e_N)=(i_M(u)e_M)^x,\qquad h(e'_N)=(j_M(\xi_M(u))e'_M)^y.
\]
These equations express compatibility at the level of the torus presentations in Kottwitz–Shelstad (KS) §§3.2–3.3. Simultaneous translation accounts for reparametrization of representatives by $t\mapsto s(t)u$. The ordinary change of conjugate pairs with fixed origins uses $u=1$.

## Consequences and scope

Write $A_N(\gamma)$ for `classImage N γ`. The conclusion is $g(A_N(\gamma))=A_M(h(\gamma))$. With both point automorphisms equal to the identity one obtains equality for changes of diagram as above. This is an equality of sets even without imposing Weyl compatibility. Under that additional hypothesis [Norm](Norm.md) identifies the nonempty sets over an algebraically closed field of characteristic zero with single classes.

The second assertion uses $K=\bar F$, $N=M$, and the [coefficient action](../../GroupScheme/GaloisPointRational.md) of $\sigma\in\operatorname{Gal}(\bar F/F)$ on $G$ and $H$. Commutation with the twists follows from their definition over $F$. The assertion gives equivariance assuming the torus and origin conditions for $\sigma$. Establishing those conditions from an endoscopic datum, including the descent of the chosen origins, is a separate issue.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–28, changes of pairs after (3.2.1), Theorem 3.3.A, (3.3.1) and Lemma 3.3.B. The pointwise transport law with paired translation is a consequence of the torus presentation.
