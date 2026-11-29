# Existence of cuspidal projections on parabolic quotients

`Langlands.Global.cuspidalProjectionExistence` proves
`Langlands.Global.CuspidalProjectionExistenceStatement.{u}` for arbitrary `u`.
Given an automorphic function `φ` on `U_Q(𝔸) M_Q(F) \ G(𝔸)`, it gives an
automorphic function on the same quotient that is cuspidal along `Q`. At each
ambient right translate, the input and the projection have absolutely convergent
and equal pairings against every Levi cusp form on the norm-one rational quotient.

The proof applies `cuspidalProjectionExistenceReduction`. The theorem
`continuousCuspidalProjectionExistence` supplies a continuous, moderate-growth
cuspidal representative `ψ₀` with the required pairings. It constructs this
representative by finite Iwasawa unfolding and smoothing cuspidal Hilbert-space
vectors on the norm-one Levi. In matrix size zero the closed embedding makes the
adelic group a single point, so `ψ₀` is already automorphic.

In positive matrix size, `parabolicReproducingKernel` supplies a smooth compactly
supported kernel `α` whose left archimedean compact translates span a
finite-dimensional space and whose right convolution reproduces `φ`. The
reduction takes the right convolution of `ψ₀` by `α`. Convolution preserves
moderate growth, left invariance and cuspidality, and gives smoothness, a finite
level and archimedean compact finiteness. The estimates from
`leviCuspFormPairingMajorant` justify absolute convergence and Fubini for the
convolved pairings. The pairing of the convolution of `ψ₀` by any test kernel
agrees with that of the convolution of `φ` by the same kernel. For `α`, this
gives the required pairing identity by reproduction.

If a test kernel annihilates `φ`, the convolved `ψ₀` has zero pairings and
remains cuspidal, so `parabolicCuspidalVanishing` makes it zero. Differentiating
the convolution by `α` transfers the action of each element of the enveloping
algebra centre to a new test kernel. When the element belongs to the
finite-codimension ideal annihilating `φ`, this new kernel annihilates `φ` and
hence also `ψ₀`. The same ideal therefore gives centre finiteness of the
projection.

The pairings are those of Bernstein–Lapid, *On the meromorphic continuation of
Eisenstein series*, §6.2, p. 202, (6.8). The convolution and centre-finiteness
argument adapts the converse of the automorphy criterion in Mœglin–Waldspurger,
*Spectral Decomposition and Eisenstein Series*, I.3.5, p. 48. It uses their
cuspidal decay and pairing estimates (I.2.12 and I.2.18), vanishing criterion
(I.3.4) and reproducing-kernel lemma (I.2.17), which draws on Harish-Chandra,
*Discrete series for semisimple Lie groups II*, §8, Theorem 1.
