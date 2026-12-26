# Root spaces under a regular twist of a split Cartan subalgebra

Let $\mathfrak g$ be a finite-dimensional complex Lie algebra,
$\mathfrak h$ a split Cartan subalgebra
(`Langlands.Algebra.HarishChandra.IsSplitCartan`), and
$\mathfrak q=$ `rootSubmodule H` the sum of the nonzero weight spaces of
$\mathfrak h$. Let $\sigma$ be a regular twist (`IsRegularTwist H σ`): a
Lie algebra automorphism with $\sigma(\mathfrak h)\subseteq\mathfrak h$ whose
fixed vectors all lie in $\mathfrak h$. These definitions are in
`Langlands.Stabilization.Local.Archimedean.HarishChandraMap`. This module
proves the structural facts about $\mathfrak q$ behind the setting of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.1.4–IX.1.5: the decomposition $\mathfrak g=\mathfrak h\oplus\mathfrak q$,
the stability of $\mathfrak q$ under $\sigma$, and the invertibility of
$1-\sigma$ on $\mathfrak q$.

## Statements

- `IsRegularTwist.map_eq`: $\sigma(\mathfrak h)=\mathfrak h$.
- `IsRegularTwist.mapsTo_rootSubmodule`: $\sigma(\mathfrak q)\subseteq\mathfrak q$.
- `rootSubmodule_disjoint`, `rootSubmodule_sup`, `rootSubmodule_isCompl`:
  $\mathfrak q\cap\mathfrak h=0$ and $\mathfrak q+\mathfrak h=\mathfrak g$,
  so $\mathfrak g=\mathfrak q\oplus\mathfrak h$.
- `IsRegularTwist.sub_injective`: the restriction of $\sigma-1$ to
  $\mathfrak q$ is injective. Since $\mathfrak q$ is finite-dimensional, it is
  an automorphism of $\mathfrak q$.
- `IsRegularTwist.starDiscriminant_ne_zero`:
  $D_\star(\sigma)=\det(1-\sigma\mid\mathfrak q)\neq0$ (`starDiscriminant`).

## Proofs

`map_eq`: $\sigma$ restricts to an injective linear endomorphism of the
finite-dimensional space $\mathfrak h$. Such a map is surjective.

`mapsTo_rootSubmodule`: let $f:\mathfrak h\to\mathfrak h$ be the restriction
of $\sigma$, an isomorphism by `map_eq`. If $y$ lies in the weight space of a
weight $\chi\neq0$, then $\sigma y$ lies in the weight space of
$\chi\circ f^{-1}$. This uses `LieEquiv.mem_weightSpace_apply_iff` from
`Langlands.Algebra.HarishChandra.SplitCartanEquivalence`. The weight
$\chi\circ f^{-1}$ is again nonzero, so $\sigma y\in\mathfrak q$.

`rootSubmodule_disjoint`: the generalized weight spaces of the abelian, hence
nilpotent, Lie algebra $\mathfrak h$ are independent (Mathlib's
`iSupIndep_genWeightSpace`). Each weight space lies in the corresponding
generalized weight space. The zero weight space is $\mathfrak h$ by the split
Cartan hypothesis. So $\mathfrak h$ is disjoint from the sum of the nonzero
weight spaces.

`rootSubmodule_sup`: by the split Cartan hypothesis the weight spaces span
$\mathfrak g$. The zero weight space is $\mathfrak h$, and every nonzero
weight space lies in $\mathfrak q$.

`sub_injective`: if $x\in\mathfrak q$ and $\sigma x-x=0$, then $x$ is fixed
by $\sigma$, so $x\in\mathfrak h$ by regularity. Then
$x\in\mathfrak q\cap\mathfrak h=0$.

`starDiscriminant_ne_zero`: since $\sigma$ preserves $\mathfrak q$, the
definition of `starDiscriminant` takes its first branch, the determinant of
the restriction of $1-\sigma$ to $\mathfrak q$. A determinant vanishes only
if the kernel is nonzero. As in `sub_injective`, the kernel is zero.
