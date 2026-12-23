# Weyl transport of a representation of the enlarged Levi

AGIKMS (arXiv:2410.13504v3, §1.7) transports a representation by
conjugation with the inverse of the chosen representative. For two
stable parabolics, let $u$ be the special representative, carrying the
source split part to the target split part. Assume `WeylReflection`, so
$\tau(u)=u m$ with $m$ in the source zero Levi. Write $i$ for the
inclusion and $\epsilon$ for the reflection.

`WeylReflection.pullLevi` is the continuous group isomorphism from
the enlarged target Levi to the enlarged source Levi given by
$y\mapsto g^{-1}yg$, where $g=i(u)$ for `false` and
$g=i(u)\epsilon$ for `true`. For $i(u)$ the conjugation criterion on
the special chart follows from the split parts. On the other chart
conjugation sends $\epsilon i(x)$ to $\epsilon i(umxu^{-1})$.
Multiplication by $m$ preserves membership in the source Levi. These
criteria also prove the assertion for the second representative since
$\epsilon$ belongs to the enlarged source Levi.

`pullCoefficient` pulls a Hilbert representation $\pi$ back by this
isomorphism. Write $\sigma$ for its original restriction to the source
zero Levi and $B=\pi(\epsilon)$. For positive sign `pull_zero` identifies
the target zero-Levi action with `w.act σ` by the conjugation equation
of the special lift. `pull_reflection` computes the target reflection
as $B\sigma(m^{-1})$ by `pull_epsilon`. For negative sign
`pull_zero_outer` and `pull_reflection_outer` give the same two formulas
with $\sigma$ replaced by its pullback under $\tau$, since the extra
conjugation fixes $\epsilon$. Thus both formulas use precisely the
coefficient operator `transfer` of the reflected integral.
