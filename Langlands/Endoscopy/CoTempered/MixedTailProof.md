# The ascending Jacquet bound

The theorem `mixedTail` proves `MixedTailStatement`, the Jacquet module calculation for the inclusion at the start of AGIKMS §7.6. Write $d=2x+1$, $t=2y+1$ and $m$ for the multiplicity at $d$.

## Vanishing and the even rule

The private lemma `zero` turns full vanishing in the tempered derivative system, `X.system.deriv C.ρ C.d σ = none`, into vanishing of the undivided power $J_x^m$ on the atom of $\sigma$ by `JacquetSpectrum.Top.none_iff`, using the parameter equality `X.param σ = φ`. For the first conjunct, `EvenStandard.tail` applied to this vanishing, the cuspidal derivative identities, the tempered derivative criterion and the pair restrictions of `MixedTail.Data` produces a tail $\pi$ of the integral derivative, with the generator restriction. This is the even rule of `MixedCharacter` for `Data.even`.

## The initial bound

The private lemma `initial` treats the first step, of order $m-1$ at $x$. In case (4c) the multiplicity $m$ is even. With the vanishing from `zero` and the cuspidal derivative identities, `PreviousDerivative.even_single` identifies the undivided power $J_x^{m-1}$ on $\sigma$ as a singleton with coefficient $(m-1)!$. Since this coefficient is nonzero, `EvenStandard.targetRank` writes the label of the singleton as the target of an irreducible $w$. By `DerivativeRank.divided_single` the integral derivative is the singleton on $w$ with coefficient one. The tail $\pi$ makes the same integral derivative the singleton on the standard label of $\pi$, so the two labels agree. The occurrence field of `MixedTail.Data` says that the standard module $L[\pi]$ has a nonzero coefficient at this label. Hence $J_x^{m-1}$ on $\sigma$ is bounded by $(m-1)!\,L[\pi]$.

## The ascent

The private function `steps` lists the representations reached by successive full derivatives at the lengths $d+2, d+4, \dots$, starting from $\pi$, and `steps_succ` shows that each step is one full derivative. Unfolding `ascendTail` shows that the final tempered label $\tau$ is reached after $(t-d)/2$ steps; when $t=d$ there are no steps.

The private lemma `rising` proves, by induction on the number $l$ of steps with $d+2l\le t$, two facts. First, the composite `rise` of the Jacquet operators at the lengths $d+2,\dots,d+2l$ sends $L[\pi]$ to $L$ applied to the atom of the current representation. Second, the counts of the current parameter at every length strictly above $d+2l$ agree with those of $\varphi$. For $l=0$ this second fact holds because the even replacement `afterEven` changes only the lengths $d$ and $d-2$ (lemma `higher`). In the inductive step, let $k=d+2(l+1)$. The count at $k$ equals that of $\varphi$, which `StarChain.single` gives as one. By `JacquetSpectrum.single_eq_some_iff`, success of the full derivative at $k$ is then the equality of the single undivided Jacquet operator at $k$ with the atom of the next representation, since $1!=1$. The commutation field of `MixedTail.Data` moves this operator past $L$, which gives the first fact for $l+1$. For the second, the tempered derivative criterion identifies the new parameter as `lowerBlocks` at $k$, which changes no length strictly above $k$ (lemma `higher_lower`).

## Conclusion

Write $(m-1)!\,L[\pi]$ as $J_x^{m-1}(\sigma)$ plus an effective class $v$. The composite `rise` is $\mathbb{N}$-linear, so applying it gives $(m-1)!\,L[\tau]$ as `word X C σ` plus the effective class `rise v`. Hence the word is bounded coefficientwise by $(m-1)!\,L[\tau]$.
