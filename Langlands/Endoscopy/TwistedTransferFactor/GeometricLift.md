# The geometric cochain at one twisted match

`GeometricLiftStatement` is a geometric-point version of KS Lemma 4.4.A with a change-of-representative formula. Over a field of characteristic zero, fix a derived cover, an automorphism, a stable maximal torus, an `InnerSection` and a `GeometricLift` as below. There is a unique cochain $v$ on the absolute Galois group valued in the preimage torus $T_{\mathrm{sc}}$ whose image in the cover is $g u(\sigma)\sigma(g)^{-1}$. It is locally constant, its coboundary maps to the central defect of $u$, and $(1-\theta)\pi(v(\sigma))=t/\sigma(t)$. Replacing $g$ by $g'$ with equivalent torus coordinate $t'$ gives a unique $z$ in the preimage torus mapping to $g'g^{-1}$. Then $t'=(1-\theta)\pi(z)\,t$ and the new cochain in the cover is the image of $zv(\sigma)\sigma(z)^{-1}$.

All points here are taken over an algebraic closure of the ground field. `StableTorus` uses a maximal torus $T$ of the group scheme $G$ with an automorphism $\theta$ induced by the given automorphism $\alpha$ of $G$. The choice `A` replaces just the maximal torus in the original `AlgebraicFundamentalGroup.Choice`, retaining the same simply connected cover of the derived group. Write $r$ for its map to $G$, $\pi$ for the induced map of tori and $j$ for the inclusion of $T_{\mathrm{sc}}$ in the cover. `diff` is $\pi/\theta\pi$ on points.

`InnerSection` supplies the locally constant map $u$ to the cover with central defect $u(\sigma)\sigma(u(\tau))u(\sigma\tau)^{-1}$. The element $x$ of `GeometricLift` satisfies $\sigma(x)=r(u(\sigma))^{-1}x\alpha(r(u(\sigma)))$. Its transport by $g$ is $r(g)x\alpha(r(g))^{-1}=t$ in the embedded torus. The twisted centralizer of $t$ on geometric points is required to lie in the torus. For each $\sigma$ there must be a torus point $b$ with $t\theta(b)=\sigma(t)b$. This last condition expresses rationality of the class modulo $(1-\theta)T$.

These are the point hypotheses used in the lemma. The statement does not assert existence of the matching diagram, or that the cochain on a single torus has trivial defect. The formula for changing $g$ records the two coordinates needed for the total boundary in the relative complex.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 38–39, construction of $v$, Lemma 4.4.A and the following calculation of its coboundary and the relative class.
