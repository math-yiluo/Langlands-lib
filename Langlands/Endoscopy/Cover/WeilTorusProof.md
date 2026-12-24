# Proof of unitarity and twist compatibility

`weilTorus` proves `WeilTorusStatement` in `Langlands.Endoscopy.Cover.WeilTorus`. For each projection the statement assumes an ordinary torus correspondence with the stated fiber and unitary criteria, together with bounded cochain lifting. The two compatibilities used in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, proof of Proposition 2.9.3, p. 43, follow from the evaluation formula of `torusCover` and the unitary property of ordinary torus duality in Appendix B, Lemma B.1. The argument in `unitaryAndTwist` works for any projection for which this formula holds. Write $u$ for the map from the original extension to the finite pushout and $r$ for the projection of the pushout to the base.

Every point of the pushout is a product of a central root of unity and the image of a point of the original extension. Since the character is genuine, the central factor has norm one. To check unitarity it therefore suffices to work on the original extension. In the twist identity the same central factor occurs on both sides and its projection to the base is trivial.

Fix a bounded lift $b$ of the specified two-cocycle. For $c=bz$, the images of $c$ and $z$ are bounded simultaneously. The two implications use compact images of products of compact sets under division and multiplication. The formula $\theta_c(u(s,\lambda))=\lambda(b)L(z)(s)$ now gives the result by ordinary unitarity, since $\lambda(b)$ has norm one and the projection to $s$ is surjective. Replacing $c$ by $cy$ for an ordinary cocycle $y$ replaces $z$ by $zy$ by cancellation of $b$. Multiplicativity of $L$ and the calculation on the central factor give the twist identity on the whole pushout,

$$\theta_{cy}(p)=\theta_c(p)L(y)(r(p)).$$

The cocycle $y$ here may be unbounded.

We apply this argument to the correspondence supplied by `torusCover` at the integer Frobenius pullback for a nonarchimedean local field of characteristic zero, at `RealWeil.toGalois` and at the trivial projection of `ComplexWeil`. The proof retains the same character and parameter bijections in all the conclusions for each finite character and its representing cocycle. Finally every automorphism of $\mathbb C$ over itself is the identity. Normalization makes every two-cocycle trivial in this case, and the identity pair lifts it. This last assertion of bounded lifting holds for every commutative group scheme in the complex clause, independently of any correspondence.
