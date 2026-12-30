# Standard modules with a component-tempered tail

`ComponentHNTExistenceStatement` states a conditional form of the existence
and counting result for highly non-tempered summands. It uses the packet
criterion for the tail of **each** standard module. This file gives definitions
and a statement only.

## Source and convention

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§6.4, p. 109, obtain the orthogonal Langlands classification from that of
SO. See in particular the paragraph before Definition 6.4.1, that definition,
and Lemma 6.4.2 and its proof on pp. 109–110. Compare the orthogonal
conventions in §1.10, pp. 29–33, and Example 4.4.7(1), p. 92. The following
implementation of temperedness uses `Classification.LocalGroup.ComponentTempered`
from `LocalPacketTemperedness`. The group models and the hypotheses packaging
the argument are internal to this formalization.

For `L.AbelianIndexTwo` the supplied identity subgroup is abelian of index
two. Use `L.Unitary`, by `componentTempered_iff_unitary`. For a torus with
this finite extension, unitary representations on restriction have unitary
torus constituents, and in the other direction an invariant positive form
on the restriction can be averaged over the two cosets. This includes a split
orthogonal plane and also works for a compact orthogonal plane. On every
other model, `componentTempered_iff_modCenter` gives exactly `L.Tempered`,
including the index-one case. The general `IsTemperedModCenter` and the
normalizations of induction and of the opposite segments are unchanged.
The criterion presupposes the actual algebraic identity subgroup in the
model. It does not assert an equivalence on arbitrary abstract groups
between the two branches.

## Two split examples

Take a nonarchimedean local field as in §6, split $O_4$, and distinct
quadratic characters $\chi,\chi'$ as in Example 4.4.7(1). In the induction
$\chi\rtimes\pi_{\chi'}$ the Levi is $GL_1\times O_2$ and the residual
parameter is $\chi'\oplus\chi'$. On $SO_2(F)=F^\times$, inversion fixes
$\chi'$, which has two one-dimensional extensions differing by determinant.
Take the one denoted $\pi_{\chi'}$ there. A nonzero diagonal coefficient of
this unitary character has constant positive modulus. The centre of
$F^\times\rtimes\langle\mathrm{inv}\rangle$ is $\{1,-1\}$. Modulo it the
images of the translates of the units by successive uniformizer powers are
disjoint with equal positive Haar measure. Thus the modulus is in no finite
$L^{2+\varepsilon}$ there. On the identity torus modulo its own centre
there is only a point. In the notation below, $m_0=0$ and
$\tau_0=\pi_{\chi'}$. Already the inducing standard module needs the
component criterion. Here $a=b=1$, so the central induction leads to the
larger group and the two summands displayed on p. 92 fit the odd bound.

There is a second test even if the ambient parameter must be non-tempered.
In split $O_6$ use $GL_2\times O_2$ and the same residual parameter. Pair
$\chi\boxtimes S_1\boxtimes S_2$ with its dual in the hyperbolic part.
This symplectic block occurs twice, so their sum has an orthogonal form,
and the total determinant is trivial. The Deligne factors are trivial,
whereas the Arthur factor is nontrivial. This gives a co-tempered parameter
with non-tempered associated ordinary parameter. With $a=1,b=2$ the new
multisegment is $2[1/2,1/2]_\chi$ and **both** tails are $\pi_{\chi'}$ on
the split plane. This example is an application of Definition 6.4.1,
separate from the example printed on p. 92. These examples describe the
intended group and packet models. They are not constructions of local
fields or packets in this module.

## Hypotheses and conclusion

Write $a=2\alpha+1$ and $b=2\beta+1$. `HalfMultisegment.hnt` adds two
copies of each positive translate of the length-$a$ segment, with midpoints
$\beta,\beta-1,\ldots,\kappa$ when this list is nonempty. Midpoints are
stored doubled. The following dictionary is relative to `HighlyNonTempered`.

| Original | Component version and scope |
| --- | --- |
| `IsStandardModule` | `IsComponentStandardModule` retains positivity, a realization `Induced`, weakly decreasing midpoints and `HasHead`. Replace the tail test by `ComponentTempered` for both the given $\pi_0$ and the candidate summand. |
| `HNTTempered` | `ComponentHNTTempered` tests $\tau$ by the component criterion. Keep equality of the group and representation pair with $\tau_0$ for even $b$ and an injection into the central segment induced with $\tau_0$ for odd $b$. The inducing standard module tests $\tau_0$. |
| `IsHighlyNonTempered` | `IsComponentHNT` uses the preceding two predicates with the same $\tau$ and $m=m_0.\mathrm{hnt}(\rho,a,b)$. |
| `ExistenceInputs.ag`, `.sub` | `ComponentExistenceInputs.ag`, `.sub` give the two directions between opposite embedding and the component standard module on the marked summands for the fixed inducing occurrence $d$, fixed $m$, and allowed $\tau$. The forward implication needs positivity. `Embeds` is unchanged. |
| `.tadic` | Given the inducing component standard module, require a unique marked summand with the opposite embedding for each allowed $\tau$. This combines existence and uniqueness and restricts uniqueness to the tails used here. |
| `.central` | Given the same standard module and odd $b$, require a nonempty set of allowed group and class pairs of cardinality at most two. As in the original input the bound counts literal pairs on the supplied models. Identifying isomorphic copies requires consistent models or separate transport. |
| `HighlyNonTemperedExistenceStatement` | For one block, a splitting of the actual induction at `N`, the standard module for the label at $d$, and these four local inputs, obtain a marked highly non-tempered summand with intertwining inclusion and left inverse. It is unique for even $b$ and the set has cardinality at most two in either parity. |

The four inputs abstract the steps of the argument on pp. 109–110, including
the opposite embedding criterion and the Jacquet-module calculation. The
old implications restricted to full-centre tempered tails alone supply no
such calculation for the displayed character. The revised inputs explicitly
require it on the enlarged class where relevant. As in the original statement,
the connection between the chosen block and $\rho,a,b$ is supplied through
the hypotheses. No classification or Jacquet-module theorem is inferred
from an abstract `StandardModules` record.
