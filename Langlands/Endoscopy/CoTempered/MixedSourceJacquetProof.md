# Recovering the Jacquet identity from simultaneous deep lifts

`mixedSourceJacquet` proves [MixedSourceJacquetStatement](MixedSourceJacquet.md).
For a `GLTransport` with arbitrary input key, `Presents` and `DeepMatching`
imply [Charts.Jacquet](MixedSourceLevis.md). The construction of matching
deep levels remains a hypothesis. The key point is that the trace identity
at large powers determines the one at power zero, even though the lifts
are only assumed to match at sufficiently large powers.

## The twisted trace at a stable cut

Fix a cut $s$ with $\operatorname{reflect}(s)=s$. Write $q$ for the block
Jacquet quotient map `S.jacquetMk` and $T$ for the input operator. In
`single_mk`, put $q(v)$ in the summand indexed by $s$ and project to the
reflected summand. Stability recovers $q(v)$, so applying the coefficient
map gives $q(Tv)$. This proves that the unsigned diagonal block
`jacquetOperator Y s` is the operator induced by $T$.

In `eventual_input`, the equivalence `S.jacquetModuleEquiv` identifies
$q$ with the quotient by the unipotent radical relations, giving the
required kernel equality. The normalized Levi action on classes uses the
inverse half modulus evaluated through the Levi chart `P.e`. These facts
and surjectivity of $q$ allow us to apply
[`Jacquet.deepTranslate`](../../Representation/Jacquet/DeepTranslateProof.md).
The ambient measure is the Haar measure transported by `Y.target.symm`.
Pullback along `Y.target` in `inputTrace` cancels the inverse pullback
in `C.lift`. Thus for large $n$ the input trace on the lift is
$J_s(L_{a^n}\varphi)$, where $J_s$ denotes the twisted Jacquet trace,
$a$ the chosen central element and $L$ left translation.

## One depth bound for the transfer identity

Fix a finite virtual character $v$ realizing the input trace on matching
ambient tests. For matching Levi tests $\varphi, (\psi_w)_w$,
`DeepMatching` supplies the twisted level $C$, ordinary levels $C'_w$
and units $\chi_w$. Extend $\sum_w \chi_w^n C'_w.\mathrm{lift}(n)$ by zero
from the identity component to the full group. Restricting recovers the
sum, so `Presents` turns the eventual row identities into ambient matching.

For each irreducible $\pi$, apply
[`Ordinary.eventual_theta`](../Classification/LocalPrincipalLiftsProof.md)
at every relevant Weyl index $w$. Intersect the finitely many depth
bounds and use linearity of extension by zero and of the character.
Intersect again over the support of $v$ and impose the bounds for ambient
matching and the twisted trace. The transfer property of $v$ now gives,
for all sufficiently large $n$,

$$
 J_s(L_{a^n}\varphi) =
 \sum_{\pi\in\operatorname{supp}(v)}\sum_w
 v(\pi)\,\chi_w^n\,J_{q_w}(\pi)(L_{(a'_w)^n}\psi_w).
$$

Here $q_w$ is the ordinary parabolic label `label x.G s w.down.val`
and $a'_w$ is the central element of $C'_w$.

## Returning to the original tests

The [CentralTrace lemmas](../Classification/LocalPrincipalJacquetProof.md)
express both sides as sequences $\ell(D^n x)$ with $D$ injective on a
finite-dimensional space. Multiplication by $v(\pi)\chi_w^n$ scales the
functional by $v(\pi)$ and the operator by the nonzero $\chi_w$. Products
of spaces realize finite sums and the difference. For the difference,
the orbit eventually lies in $\ker\ell$. The subspace of vectors whose
whole forward orbit lies there is $D$-stable, and $D$ restricts to an
automorphism on it. Consequently the initial vector also lies there.
This is the argument behind `CentralTrace.at_zero`.

At zero the translations are identities and every $\chi_w^0$ is one.
Interchanging the finite sums gives `Ordinary.jacSum v` at each $\psi_w$,
as required. This argument on integrated tests adapts the central
character calculation in B. Xu, *On the cuspidal support of discrete
series for p-adic quasisplit Sp(N) and SO(N)*, Appendix C,
`1504.08364.tex`, lines 2711–2791 (`xu-cuspidal-support-1504-08364-tex`,
SHA-256 `9e70818be55e484d4f59d1a6f0b5868508b31c7e43c516f087b4669e50866ed6`).
