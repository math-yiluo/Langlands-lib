# Computing the correction for a smooth affine homomorphism

`framingRank` proves `FramingRankStatement`. Choose identity components $A=F^0$ and $B=P^0$. The lemma `neutralMap` lifts the restriction of $f$ to a homomorphism $g:A\to B$ by connectedness. The inclusion of $A$ is open and closed over a field, so the composite $A\to P$ is affine and smooth of relative dimension $r$. The factorization through the monomorphism $B\to P$ expresses $g$ as a base change of that composite, retaining both properties.

`GeometricChevalley.on_component` supplies a Chevalley quotient $q:B\to D$ with smooth affine kernel of dimension $d$. In `compositeKernel`, cancellation of the kernel pullback squares shows that $\ker(qg)\to\ker q$ is the pullback of $g$. It follows that $\ker(qg)$ is affine and smooth of dimension $r+d$. The neutral component $A$ represents its own identity component and has the ranks $(b,s)$ of $F$. Since $D$ is proper, `PicardKernelComparison.affineRank_eq_of_affineKernel` gives $s=r+d$ without requiring connectedness of $\ker(qg)$.

Finally the dimensions of $A$ and $B$ are $s+b$ and $d+a$. Uniqueness of relative dimension applied to $A\to B\to\operatorname{Spec} k$ gives $s+b=r+(d+a)$. Cancellation gives $b=a$.
