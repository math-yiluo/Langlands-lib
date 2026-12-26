# The twisted automorphism of the middle term of the single mixed block

The module `Langlands.Endoscopy.CoTempered.MixedNormalizedMiddle` derives, from the
single-block induction side `MixedNormalizedSingleStatement` (module
`Langlands.Endoscopy.CoTempered.MixedNormalized`), a twisted linear automorphism of the
induced middle term $\hat I_0$ of an extension, compatible with Arthur's actions on
the submodule and on the quotient. This is the step in the proof of AGIKMS Proposition 4.5.2
where the mixed block $X_k=\varphi_0\boxtimes S_2$ is treated on its own.

## Setting

Let $X$ be a family of A-parameter representations
`X j : ARep nonarchimedean (weilSubgroup F E) (d j)` indexed by `Fin (m + 1)`, with common
parity, positive dimensions, and with the block $X_k$ of shape $\varphi_0\boxtimes S_2$
(`MixedOperators.Shape (X k)`, whose base $\varphi_0$ has dimension $e$); the hypothesis
`h₀` states $e+e=d_k$. Write
$\theta$ for the pinned twist `glTwist σ` of $\mathrm{GL}_{d_k}(E)$. The binders on $\sigma$,
$\psi_W$, the self-dual pair $(\psi,\mu)$ and the full correspondence $c$ are those of
`MixedNormalizedSingleStatement`.

Let `tgt₀`, `low` and `base` be Arthur rows (`MixedOperators.ArthurRow`) of the one-block
families $\widehat{X_k}$ (`swapRep (X k)`), $X_k^{A}$ (`diagonalA (X k)`, the diagonal
restriction) and $\widehat{\varphi_0}$ (`swapRep hX.base`): representations of
$\mathrm{GL}_{d_k}(E)$, resp. $\mathrm{GL}_e(E)$, with these L-parameters and with Arthur's
actions intertwining $\theta$. Let
$\hat I_0$ be the normalized induction
$\mathrm{base}\,|\det|^{-1/2}\times\mathrm{base}\,|\det|^{1/2}$
(`MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)`), and let
`ext₀` be an exact sequence
$0\to \mathrm{low}\xrightarrow{j}\hat I_0\xrightarrow{q}\mathrm{tgt}_0\to 0$
(`MixedTransition.Extension`).

## Result

`MixedOperators.exists_middle_twist` assumes `MixedNormalizedSingleStatement` and the data
above. It gives a linear automorphism $\beta$ of $\hat I_0$ such that

- $\beta(I_0(g)x)=I_0(\theta g)\,\beta(x)$ for all $g$ and $x$ ($\beta$ is $\theta$-twisted);
- $q(\beta x)=A_{\mathrm{tgt}_0}(q x)$, with $A_{\mathrm{tgt}_0}$ Arthur's action of `tgt₀`;
- $\beta(j x)=j(A_{\mathrm{low}}\,x)$, with $A_{\mathrm{low}}$ Arthur's action of `low`.

## Proof

1. Apply `MixedNormalizedSingleStatement` to the family over `Fin 1` whose only block is
   $X_k$, at the index $0$, with dimensions $d'=(d_k)$. Its parity and positivity hypotheses
   are those of $X$ at $k$, and its sums $\sum_j d'_j$ reduce to $d_k$ by definition, so `h₀`,
   `tgt₀`, `base` and `ext₀` are accepted unchanged.
2. The statement asks for a row `sub` of the family $\widehat{X'}$ with the block at $0$
   replaced by $X_k^{A}$ (`Function.update`). Over `Fin 1` this family equals the constant
   family $X_k^{A}$, but not by definition. The fields of `ArthurRow` other than `parameter`
   depend only on the dimensions, so `sub` is `low` with only its L-parameter field transported
   along that equality. Hence `sub.rep` and `sub.action` are by definition `low.rep` and
   `low.action`, and `ext₀` is an extension of `tgt₀` by `sub`.
3. The statement then gives the induction side
   `MixedOperators.Normalized ext₀ θ a b A_low A_tgt₀`, with $a$, $b$ the mixed normalizers
   at the swapped and the diagonal block. For a family with one block both are the empty
   product (`MixedSign.normalizer_fin_one`), so $a$ does not vanish and $b/a$ extends across
   $0$ with value $1$.
4. `MixedOperators.Normalized.exists_equiv` (module
   `Langlands.Endoscopy.CoTempered.MixedNormalizedEquiv`), applied with $c=1$, gives the
   value at $0$ of the middle family as a $\theta$-twisted automorphism $\beta$ of
   $\hat I_0$ that induces $A_{\mathrm{tgt}_0}$ on the quotient and satisfies
   $\beta(jx)=1\cdot j(A_{\mathrm{low}}x)$. Dropping the factor $1$ gives the result.

## Source

S. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504, Proposition 4.5.2
and its proof.
