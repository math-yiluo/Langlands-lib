# From Weyl cosets to Levi row comparisons

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.2 p. 59 associates a subgroup of the twisted Levi Weyl group
to a pair. The proof in I.4.12 p. 97 passes from the full elliptic list on
a Levi to pair coordinates by Weyl invariants. `LeviCosets.rows` gives a
sufficient criterion for the permutation of elliptic rows used in this
step. It produces the [LeviRows](LeviRows.md) data on the family equipped
with the given transition actions.

## Data

Work over a nonarchimedean local field of characteristic zero. Fix a
proper source label $p$, a coherent ambient source measure system, the
row laws and a compatible family of lifted transitions $D$. Write $W$
for the rational twisted Weyl group of the source Levi, $U$ for its
weighted action on Levi orbital classes, and $H_i$ for the image of
`D.lowerWeyl` at the proper pair $i$ over $p$.

The input `LeviCosets` specifies the following comparisons for a second
local family $M$ giving the elliptic list on the Levi.

* A source equivalence $s$ takes Levi orbital classes to the source classes
  of $M$. `weylOn` acts on this latter space by $s U_w s^{-1}$. This action
  must preserve the cuspidal subspace of $M$. The given graded source
  subspace at $p$ consists of classes fixed by all $U_w$ whose images under
  $s$ are cuspidal.
* Each elliptic coordinate $e$ has a label $i(e)$ over $p$, an element
  $t_e$ of $W$ and an equivalence $r_e$ of stable orbital quotients with the
  pair coordinate. The inverse of $r_e$ must take fixed graded stable
  cuspidal classes back to fixed stable cuspidal classes of $M$.
* For each $i$ the elements $t_e$ with $i(e)=i$ must meet every right coset
  $H_i t$. For each $e$ one supplies a
  [matching identification](MatchingIdentification.md) from the elliptic
  matching to the pair matching along $U_{t_e}s^{-1}$ and $r_e$.

The coset condition permits repeated representatives. Applied at the
identity it gives surjectivity onto the pair labels. The forward part of
each identification gives the full row comparison of `LeviRows.compare`,
using $s U_{t_e} s^{-1}$ as the source symmetry.

## Permutation argument

Given $w\in W$ and $e$, use the coset condition at $t_e w$ to choose
$e'$ with the same label $i$ such that

$$ k=t_e w t_{e'}^{-1}\in H_i. $$

`restricts_of_mem` chooses a representative of $k$. The result on
[transition equivariance](TransitionEquivariance.md) supplies a restriction
of the pair matching to itself along $U_k$ and a stable automorphism $a$
from the actual diagram group at $i$. This uses a compatible occurrence
provided by coverage. It needs no existence of matching tests.

Transport the restriction by the two individual identifications. The
stable map becomes $r_e^{-1}a r_{e'}$, inserting `relabel` along the
equality $i(e')=i(e)$. The source map becomes

$$ (U_{t_e}s^{-1})^{-1} U_k (U_{t_{e'}}s^{-1})=s U_w s^{-1} $$

by $k t_{e'}=t_e w$. This proves `LeviRows.permute` for the full range of
`weylOn`. The proof uses neither normality of $H_i$ nor a faithful action
on orbital classes. Realizing the stated coset and identification data for
a given classification of elliptic data is a separate geometric problem.
