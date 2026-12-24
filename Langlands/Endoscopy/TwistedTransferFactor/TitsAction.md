# Twists of the pinned Tits section

`TitsActionStatement` gives equivariance of a canonical Tits section from the action on simple representatives. It deduces fixedness of the Tits representative when its torus coset contains a fixed point, and gives the Weyl action, uniqueness of the coset label and a comparison with the reduced-word definition of a Tits element.

## Hypotheses and conclusions

Take a split pinning $p$ of an affine group scheme $G$ over a field $K$, with torus $T$ and Weyl group $W$. Use a section $n$ satisfying `TransferFactor.IsCanonicalTitsSection`. Thus the representative of each Weyl element can be computed from any reduced word using the pinned normalizer points. The following facts concern this section.

* The action of $n(w)$ on the character lattice is $w$. Equality $n(u)t=n(v)t'$ for $t,t'\in T(K)$ implies $u=v$.
* If the pinned simple representatives satisfy `TransferFactor.IsSimpleTitsElement`, then the section values satisfy `TransferFactor.IsTitsElement`.
* A `TitsAction` consists of a permutation of the simple roots and an automorphism $b$ of $W$ compatible with the simple reflections, for a group homomorphism $f:G(K)\to G(K)$ preserving $T(K)$ and taking the pinned simple representatives to the corresponding permuted ones. Then $f(n(w))=n(b(w))$. In particular, if $f(n(w)t)=n(w)t$, then $b(w)=w$ and $f(n(w))=n(w)$.

The last assertion applies to the coset determined by $h^{-1}\sigma(h)$ in the splitting formula when the point is fixed. The statement works on points to allow semilinear actions as well. It does not assert existence of the canonical section or construct the action on simple representatives.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.1–2.2 pp. 3–5, reduced expressions, equivariance (2.2.1) and its use in Proposition 2.2.3.
