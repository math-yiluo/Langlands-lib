# Prescribed lifts from induction on connected support strata

`Langlands.Aubert.General.RationalPointFamily.Connected.RankDescentStatement`
gives a qualified uniqueness criterion on the full category $C$ of
finite-length smooth complex representations of the rational points of a
connected reductive group over a nonarchimedean local field. Fix a maximal
split torus and a generic cocharacter. Write $j_t:A_t\to C$ for the
inclusion of `Connected.Rank` at support size $t$. This retains all
association classes of that size.

Write composition right to left. For each $t$ assume an adjunction
$I_t:B_t\rightleftarrows A_t:R_t$ with $I_t$ on the left and $R_t$
faithful. Let $F,E:C\to Z$ be additive functors preserving finite
colimits, with $Z$ preadditive. Prescribe isomorphisms
$\gamma_t:Fj_tI_t\simeq Ej_tI_t$. The following conditions are equivalent.

1. Each $\gamma_t$ is natural on **all** maps $f:I_tY\to I_tW$ of $A_t$.
   Explicitly, $\gamma_{t,W} F(j_tf)=E(j_tf)\gamma_{t,Y}$.
2. There is a unique natural isomorphism $\beta:F\simeq E$ whose
   restriction to $j_t I_t$ equals $\gamma_t$ for every $t$.

## Interpretation for duality

The intended second adjunction takes the sum of normalized inductions
from the product of cuspidal Levi categories at rank $t$ as $I_t$, and
its family of opposite Jacquet functors as $R_t$. Faithfulness is a joint
condition. The statement allows any such presentation. For comparison of
covariant functors such as Aubert duality take $Z=C$. For contravariant
functors such as Bernstein duality take $Z=C^{\rm op}$ and use `rightOp`.
An exact contravariant functor then preserves finite colimits with this
codomain.

Induction comparisons and a chosen identification of the two functors
on the cuspidal Levi categories prescribe the $\gamma_t$. Uniqueness is
relative to those maps. With compatible counits, the test on the full
image is the action test formulated in `InducedComparisonStatement` when
the comparison also has a target adjunction. Preservation of individual
adjunction maps is not used to dispense with the action test. This result
applies separately to each connected reductive group, hence also to each
of its connected reductive Levi groups. It gives no disconnected result
and asserts no extra compatibility between different choices of Levi data.

## Origin

This refines the lifting argument for the uniqueness assertions of
Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, `cheng-kaletha-2607-10660-v1`,
`Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
PDF SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
§2.6 pp. 12–14 and §3.8 pp. 42–44. The criterion comes from applying
`CounitDescentStatement` on the individual rank categories and gluing
along the support decomposition.
