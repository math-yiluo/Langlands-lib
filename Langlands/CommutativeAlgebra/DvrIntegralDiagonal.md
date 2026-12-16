# Clearing denominators of the diagonal over a discrete valuation ring

`Langlands.CommutativeAlgebra.HasIntegralDiagonal R A t d` asks for an element
$e\in A\otimes_R A$ killed by every $1\otimes x-x\otimes1$ whose image by
multiplication $\mu$ is $t^d\cdot1$. It makes sense for any commutative
$R$-algebra $A$. The exponent can be zero. At a positive exponent this
condition does not require $e$ itself to be idempotent.

`DvrIntegralDiagonalStatement` asserts the existence of such a `d` for
any uniformizer `t` in a DVR `R` and any finite flat commutative `R`-algebra
`A` whose generic fibre `K ⊗[R] A` is formally unramified over the fraction
field `K`. The statement concerns only this fixed algebra. In particular it
requires no condition of unramifiedness on its special fibre.

## Origin

This is an auxiliary assertion for the approximation in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.5, printed pp. 43–44, the cartesian
diagram and Lemma 3.5.2 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The cover there is finite flat and generically étale. The formulation here
comes from applying Mathlib's
`Algebra.FormallyUnramified.iff_exists_tensorProduct` to its generic fibre.
The resulting tensor has multiplication equal to one. A scalar power of the
uniformizer clears its denominators, and flatness makes the equalities after
clearing denominators detectable on the generic fibre. This gives a way to
choose a bound before extending the residue field. The module defines the
condition and states the existence assertion.
