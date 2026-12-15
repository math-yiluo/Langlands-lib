# Signed twist of the general linear group

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.4, p. 18, begin Arthur’s extension construction with an involution of $\mathrm{GL}_n(E)$. In zero-based indexing let $J_{i,n-1-i}=(-1)^i$ with all other entries zero. Then `Langlands.Endoscopy.glTwist σ n hσ` acts by

$$g\longmapsto J\,{}^t(\sigma(g)^{-1})\,J^{-1}.$$

Here `σ` is an $F$-algebra automorphism of $E$, applied entrywise, and `hσ` says that its square is the identity. The bar in the source denotes quadratic conjugation or the identity when $E=F$. The formula works for arbitrary fields with such an automorphism and any natural $n$. `glTwist_one` recovers `Shimura.KottwitzDual.twist` for the identity coefficient action.

`entrywiseAut_signedAntidiagonal` uses preservation of zero, one and negation. Hence the coefficient action commutes with the signed inverse transpose, as it preserves inverses and commutes with transposition. Squaring the composite now gives the identity by `twist_twist` and `hσ`. This supplies both inverse laws for the multiplicative equivalence. For a topological ring $E$ and continuous $\sigma$, `glTwistContinuous` combines continuity of the entrywise map, inverse transpose on units and multiplication. The automorphism alone does not select a Whittaker-normalized operator on a representation.
