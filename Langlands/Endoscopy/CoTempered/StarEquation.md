# The scalar equation in Corollary 6.5.2

`Langlands.Endoscopy.CoTempered.StarData.Equation` is the predicate (⋆) at one marked summand. Write $a=2\alpha+1$ and $b=2\beta+1$ for the Deligne and Arthur dimensions of the GL block. The predicate says that the function

$$
s\longmapsto
 \frac{\gamma_A(s,{}^c\psi_{\rm GL}\otimes\psi_0,\psi_E)}
      {\gamma_A(s,{}^c\psi_{\rm GL}\otimes\phi_{\pi_0},\psi_E)}
$$

has a holomorphic extension to zero with value

$$
\begin{cases}
 \langle s_u,\pi\rangle_\psi & b\text{ even},\\[3pt]
 \langle s_u,\pi\rangle_\psi / \langle e(\rho_{\rm GL},a,1),\tau\rangle_{\phi_\tau}
    & b\text{ odd}.
\end{cases}
$$

## Local factors

`StarFactors` uses a $p$-adic field $F$ and either its image in a fixed algebraic closure or a quadratic extension $E$ there. In the latter case `lift` gives a Weil lift outside $W_E$. `conjugateGL` acts on the first tensor factor by precomposition in the Weil coordinate, leaving both special linear groups fixed. In the base field case this action is trivial. `ψE` pulls the nontrivial additive character back by the trace and `μ` is self-dual for this character.

`deligne` and `arthur` give the two tensor formulas for $\rho_{\rm GL}\boxtimes S_a\boxtimes S_b$ in product bases. The block is irreducible and conjugate-self-dual. The two residual inputs have the same standard degree `n`. The numerator takes the associated L-parameter of each A-factor and tensors them, which evaluates both Arthur variables at the norm diagonal. The denominator takes the same first factor and the supplied L-parameter $\phi_{\pi_0}$. Both use `Parameter.normalizedGamma`, Arthur's $\epsilon(s)L(1+s)/L(s)$ with the same additive character and measure. `LocalFactor.ExtendsAtZero` only tests this quotient off zero in a neighborhood of zero, so individual zeros or poles there require no separate evaluation.

## Marked summand

`StarMember` selects an occurrence of an admissible irreducible class in a paired packet on a `Classification.LocalGroup`. Its character acts on the full quotient of `Packet.GoodFamily`. An optional index gives the component generator for a good block and zero for a block of the other type. `su` refers to the GL block in the ambient parameter, `eτ` to the block with Arthur length one in the parameter of the tempered residual member. Present indices must have the indicated dimensions. In particular there is no shift by the Arthur element. Character values are nonzero by the additive character law.

`StarData` retains the inducing member $\pi_0$, the ambient member $\pi$ with a split inclusion in the smooth induction `I`, and the tempered $\tau$ with supplied parameter $\phi_\tau$. The selected standard module `std` is a smooth induction with head $\pi$. Its quotient map has the same kernel as every surjection to a smooth irreducible in the specified carrier universe. `StarMaps` embeds this module in the full top induction $I_{P_2}(\pi_{M_2})$, which may have two standard summands in the odd case. `Specialization` asks for the image of the vertical map on this copy to be the image of $\pi$, and the top action on it to be the identity for even $b$ and multiplication by the residual pairing for odd $b$. `Acts` tests the paired reflection on the selected inclusion.

This separates the numerical predicate used throughout §7 from the hypotheses under which it is equivalent to the intertwining relation. In applying Corollary 6.5.2 one must identify the inductions and the multisegment of Definition 6.4.1, the parameters of the marked members, their packets, the two indicated block indices (including their absence in other type), and the normalized operators. The corollary also requires Hypothesis 6.1.1 and the ambient pairing satisfying both endoscopic character relations. No implication from these hypotheses or assertion that arbitrary marked data arise from them is part of this predicate.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See §§1.5–1.7, pp. 19–26, §1.10 pp. 29–31, Definition 6.4.1 p. 109, Lemma 6.4.3 pp. 113–114, Theorem 6.5.1 p. 114 and Corollary 6.5.2 with Remark 6.5.3 pp. 118–119. The separation of the maps from (⋆) follows the use of the same equation in §7, including the smaller mixed parameter of §7.6.
