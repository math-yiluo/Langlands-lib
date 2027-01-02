# Natural biduality for regular Ext on finite length

Let $C$ be the full finite-length category of smooth complex representations
of the rational points of a connected reductive group over a nonarchimedean
local field. Given a maximal split torus and the degreewise finite-length
property from `BernsteinFiniteness`, write $B:C^{op}\to C$ for
`rationalBernsteinAction`.

`Langlands.Aubert.General.RationalPointFamily.RationalBernsteinDualityStatement`
asks that $B$ be an equivalence and that `B.rightOp` be left adjoint to
$B$ with invertible unit and counit. The unit gives a natural isomorphism
$X\to B(B(X))$. The adjunction includes both triangle identities. This
formulation does not prescribe a resolution-level evaluation pairing.

This is the categorical formulation of Bernstein, *Representations of p-adic
Groups*, notes by Rumelhart, §5.1, Theorem 31(2), p. 100
(`bernstein-rumelhart-1992-representations`) on the sum over degrees.
See also Cheng and Kaletha (`cheng-kaletha-2607-10660-v1`), Proposition
2.5.3(1), p. 12. The statement is given here without proof.
