# Proof of propagation along the splitting formulas

`Langlands.Stabilization.Descent.splittingExtension` proves
`SplittingExtensionStatement`, the conjunction of `SplittingDiscrepancy` and
`SplittingStableExtension`. These statements record the tensor consequences
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.2.4 (10) and VII.2.5, pp. 786–787. The proof uses only linear
algebra and the hypotheses of the statements. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## The discrepancy

The private lemma `discrepancy_eq` proves `SplittingDiscrepancy`. Subtract
the ordinary sum for $a$ from the endoscopic expansion of $e$, keeping $C$
outside the sum, and combine the two sums into one sum of differences
(`Finset.sum_sub_distrib`). By hypothesis $E_i=D_i$ for each proper index
$i\neq\mathrm{top}$, so each of those terms is zero. `Finset.sum_eq_single`
then leaves the top term, whose weight is one. Linearity of
`splittingContract` (`map_sub`) turns that term into contraction of
$E_{\rm top}-D_{\rm top}$, which is the identity
\[
 e-a = C + \operatorname{splittingContract}(r_{\rm top},I_{\rm top})
                 (E_{\rm top}-D_{\rm top}).
\]
When $E_{\rm top}=D_{\rm top}$ the contraction of zero vanishes and the
identity reads $e-a=C$. So $C=0$ gives $e=a$, and $e=a$ gives $C=0$.

## Stability and independence of the level

The private lemma `contract_annihilates` shows the following. If a test $x$
satisfies $c(x)=0$, then
`splittingContract s c.dualMap d` vanishes at $x$ for every tensor $d$. The
proof is by induction on tensors (`TensorProduct.inductionOn`). A pure tensor
$k\otimes y$ gives $s(k)\,y(c(x))=s(k)\,y(0)=0$, and the assertion is
additive in $d$.

The private lemma `stable_extension` proves `SplittingStableExtension`.

1. *Descent for the fixed level.* Let $x$ lie in the ambient stable kernel.
   Each $c_i$ kills that kernel, so $c_i(x)=0$ for every index $i$. Use the
   splitting expansion of $a(k)$. By `contract_annihilates` every summand
   vanishes at $x$, so $a(k)$ kills the kernel. `Submodule.liftQ` gives a
   functional $\delta$ on the stable quotient with
   $\delta\circ\mathrm{classOf}=a(k)$ (`Submodule.liftQ_apply`).
2. *Same functional for conjugate levels.* Let $k'$ be admissible and
   conjugate to $k$ at every place outside $V$. Since $V\subseteq S$, it is
   conjugate to $k$ outside $S$. The compatibility hypothesis with `cut`
   turns this into conjugacy of the Levi intersections outside $S$. The
   invariance hypothesis on $D_i$ then gives equality of the tensors at
   $S$. Conjugacy at the places of $S\setminus V$ gives $s_i(k')=s_i(k)$.
   So each summand of the expansion of $a(k')$ equals the corresponding
   summand for $a(k)$, and $a(k')=a(k)=\delta\circ\mathrm{classOf}$.

The functional $\delta$ is built from the fixed level $k$ alone. So one
functional serves every admissible level conjugate to $k$ outside $V$, as
the statement asserts.
