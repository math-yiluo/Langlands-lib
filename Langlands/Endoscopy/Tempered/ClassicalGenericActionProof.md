# From the tempered Levi identity to the generic action: proof

`Langlands.Endoscopy.Tempered.classicalGenericAction` proves
[`ClassicalGenericActionStatement`](ClassicalGenericActionStatement.md) at all twenty
universe levels. The statement is the conditional comparison stated just before
Theorem D.2.1 of AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, pp. 181–182. It uses the normalization of
p. 30, the product calculation of Lemma 6.3.1 (pp. 106–107) and the ordinary branch of
Theorem 1.8.1(1) (p. 27). The proof only assembles results already in the Library:

* `residualSlot` (`ResidualSlotStatement`) for the residual factor,
* `cycleNormalization` (`CycleNormalizationStatement`) for each cycle factor,
* `leviNormalization` (`LeviNormalizationStatement`) for the paired Levi maps,
* `standardDescent` (`Classification.StandardDescentStatement`) for the degrees,
* `GenericIntertwining.openCellComparison` (`OpenCellComparisonStatement`) for the
  Jacquet values at zero,
* `selfMapFixesGeneric` (`SelfMapFixesGenericStatement`) for the generic summands.

The module has four auxiliary theorems. The target theorem applies `residualSlot` and
then two of them.

## Degree bounds

`classicalGenericAction_degree` works for an arbitrary index type `Index Q`. By
`standardDescent Q`, the residual index of a proper Levi is `Smaller` than $G_0$ and
every block size in `M.blocks` is less than $G_0$`.degree`. For a cycle coordinate
$i\ne r$, the hypothesis on `pos` at the position $\langle i,0\rangle$ says that $n_i$
is the entry of `M.blocks` at `pos ⟨i, 0⟩`. That entry is a member of the list
(`List.get_mem`), so $n_i<G_0$`.degree`.

## The comparison with a normalized residual factor

`classicalGenericAction_of_residual` takes every hypothesis of the statement from the
field data $\sigma$ onward, except `pos` and its block hypothesis. In place of
`IsResidualSlot` it assumes the conclusion of `residualSlot` for the residual
coordinate $r$:

* every test on $H_r$ has a matched value,
* every weight $c_a$ is nonzero, and
* there are units $p_a$ and extensions $T^{\mathrm{res}}_a$ of $\rho_{a,r}$ for
  $\theta_r$ such that
  $\sum_a c_a p_a\,\Theta_{\rho_{a,r},T^{\mathrm{res}}_a}(f)=z$ whenever `Match r f z`,
  and $\ell\circ(p_aT^{\mathrm{res}}_a)=\ell$ for every $(N_r,\psi_r)$-functional
  $\ell$ on $\rho_{a,r}$.

Here $\Theta$ denotes `BaseChange.twistedDistribution`. The theorem concludes the
last four conjuncts of the statement. None of the data $B$, $D$, $G_0$, $M$ or the
endoscopic hypotheses in smaller degree enters it. The proof runs as follows.

**Cycle factors.** For $i\ne r$ and each class $a$, `cycleNormalization` applied to
`IsGLCycle` gives totality of `Match i` and an extension $B_{a,i}$ of $\rho_{a,i}$ for
$\theta_i$. This extension satisfies $\Theta_{\rho_{a,i},B_{a,i}}(f)=z$ whenever
`Match i f z`, and it fixes every $(N_i,\psi_i)$-functional. Totality of `Match i`
uses one class $a$, which exists because $J$ is nonempty.

**Assembled extensions.** The family $T_{a,i}$ is defined by a dependent `if`: it is
$T^{\mathrm{res}}_a$, transported along $i=r$, when $i=r$, and $B_{a,i}$ otherwise.
Only the equations $T_{a,r}=T^{\mathrm{res}}_a$ and $T_{a,i}=B_{a,i}$ for $i\ne r$
are used afterwards (`dite_eq_left`, `dite_eq_right`). They turn the residual and cycle
identities into the hypotheses of `leviNormalization` for the family $T$. They also
give the factor statement
$\ell\circ\bigl((\text{if } i=r \text{ then } p_a \text{ else } 1)\,T_{a,i}\bigr)=\ell$
for every $(N_i,\psi_i)$-functional $\ell$ on $\rho_{a,i}$.

**Operator.** `leviNormalization` is applied to $w$, $A$, the weights $c$, the units
$p$ and the family $T$. The Levi sum identity is a hypothesis, admissibility and
irreducibility of the factors come from `hρ`, and the products are pairwise
inequivalent. Since $c_a\ne0$, the first part of its conclusion is
$e_a(A_a y)=p_a\bigl(\bigotimes_iT_{a,i}\bigr)(e_a y)$. With the factor statement
above this is the operator conjunct.

**Levi functionals.** The second part of the conclusion of `leviNormalization`, for
the Levi datum $(U_0,\chi_0)$ with the axes $N_i\to U_0$, turns the factor statement
into $\omega\circ A_a=\omega$ for every $(U_0,\chi_0)$-functional $\omega$ on $\pi_a$.

**Central change of lift.** Let $w'$ be a lift with $w'.\mathrm{rep}=w.\mathrm{rep}\,z$
for some $z$ in the center of the Levi. `Lift.levi_eq_of_mul_center` proves
$w'.\mathrm{levi}=w.\mathrm{levi}$. Both maps send $m$ to
$\mathrm{rep}\,m\,\mathrm{rep}^{-1}$, and
$w.\mathrm{rep}\,z\,m\,z^{-1}w.\mathrm{rep}^{-1}=w.\mathrm{rep}\,m\,w.\mathrm{rep}^{-1}$
because $zm=mz$. Hence $w'$ satisfies the same compatibility with $\theta$ and the
same finite-order condition. `leviNormalization` applies a second time, to $w'$ and the
paired maps $A'$, with the same $c$, $p$ and $T$ and the assumed sum identity for $A'$.
This gives
$e_a(A'_a y)=p_a\bigl(\bigotimes_iT_{a,i}\bigr)(e_a y)=e_a(A_a y)$, and injectivity of
$e_a$ gives $A'_a=A_a$ as linear maps.

**Generic summands.** Fix a Whittaker datum $(U,\chi)$, a Jacquet cell $C$, operators
$R_a$ and splittings $\Delta_a$. Apply `selfMapFixesGeneric`. Its multiplicity-one
hypothesis is part of the assumption on each induction with a nonzero
$(U,\chi)$-functional. For its second hypothesis, take $\omega\ne0$, $\Omega\ne0$
and $\Omega_w$ from that assumption. The Whittaker equation is literally
$\Omega_w\circ R_a=\Omega$. It remains to show $\Omega\circ P.\mathrm{map}(A_a)=\Omega_w$.
This is `jacquetValue_comp_map`, for the equivalence $A_a$ from $w.\mathrm{act}(\pi_a)$ to
$\pi_a$ and the Levi functional $\omega$ on both sides. Its hypothesis
$\omega\circ A_a=\omega$ is the Levi functional invariance above.

`jacquetValue_comp_map` states the comparison for arbitrary representations $\tau$,
$\tau'$ on one carrier, an equivalence $q:\tau'\simeq\tau$ and Levi functionals with
$\omega\circ q=\omega'\ne0$. Each `JacquetValue` hypothesis unpacks to a line
$\pi(z)$ with $\pi(0)=\tau$, a family $\Omega(z)$ continuing on its region with
respect to a subgroup containing the long representative, and `HEq (Ω 0) Λ`. Since
$\tau$ is a variable, the equality $\pi(0)=\tau$ is substituted first. After that the
heterogeneous equality relates terms of one type and becomes $\Omega(0)=\Lambda$.
`openCellComparison` then gives $\Lambda\circ P.\mathrm{map}(q)=\Lambda'$, using the
closedness, open-embedding, open-kernel, smoothness and multiplicity-one hypotheses.
Stating the lemma for general $\tau,\tau'$ is what allows the substitution, since
$w.\mathrm{act}(\pi_a)$ is not a variable.

## The target theorem

`classicalGenericAction` applies `residualSlot` to the residual coordinate: the group
$H_r$, the measure $\mu_r$, the automorphism $\theta_r$, the functional datum
$(N_r,\psi_r)$, the representations $\rho_{a,r}$, the weights $c$ and `Match r`. It
uses the two endoscopic hypotheses in smaller degree and `IsResidualSlot`. The
resulting conclusion is exactly the residual hypothesis of
`classicalGenericAction_of_residual`. The degree conjuncts come from
`classicalGenericAction_degree`, and the remaining four from
`classicalGenericAction_of_residual`.
