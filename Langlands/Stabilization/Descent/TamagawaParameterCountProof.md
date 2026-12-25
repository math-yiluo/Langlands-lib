# Proof of the parameter count

`tamagawaParameterCount` proves `TamagawaParameterCountStatement`.
The argument follows the passage to the two quotients in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.11, pp. 902–903, using the annihilator coordinates of
VII.6.6, p. 848. Write $Q_3=\prod_v I_v$ for the domain of $q_3$.

Three private lemmas of the module carry the group theory.

- `induced_equiv`: a surjective homomorphism $f:G\to H$ of commutative
  groups with kernel $N$ induces an isomorphism $G/N\simeq H$ sending
  $[x]$ to $f(x)$. This is `QuotientGroup.quotientKerEquivOfSurjective`.
- `composite_kernel`: if $\ker g=f(q(A))$, then
  $\ker(g f)=\ker f\cdot q(A)$, by pulling the kernel of $g$ back along
  $f$ (`Subgroup.comap_map_eq`).
- `annihilator_card`: for a subgroup $N$ of finite index in $G$, the
  characters $G\to\mathbb C^\times$ trivial on $N$ are as many as the
  elements of $G/N$.

**First quotient.** Write $\rho=c\iota$. Since
$\ker c=\iota(q_2(Q_2))$, `composite_kernel` gives
$\ker\rho=\ker\iota\cdot q_2(Q_2)=q_1(Q_1)\,q_2(Q_2)=N$. Both $\iota$
and $c$ are surjective, so `induced_equiv` identifies $Q/N$ with $E$ by
$[x]\mapsto\rho(x)$.

**Equality of images.** The commutative diagram identity puts
$\rho(q_3(Q_3))$ in the image of $e_V$. Conversely, lift the argument
of $e_V$ along $\pi$, then choose a preimage at each place under $f_v$.
This family belongs to $Q_3$, and its image under $\rho q_3$ is the
original value of $e_V$.

**Second quotient.** Let $m:E\to E/\operatorname{Im}(e_V)$ be the
projection. Its kernel is $\operatorname{Im}(e_V)=\rho(q_3(Q_3))$, so
`composite_kernel` gives
$\ker(m\rho)=\ker\rho\cdot q_3(Q_3)=Nq_3(Q_3)=Q_0$. As $m\rho$ is
surjective, `induced_equiv` identifies $Q/Q_0$ with
$E/\operatorname{Im}(e_V)$ by $[x]\mapsto m(\rho(x))$.

**Count.** A character trivial on $Q_0$ factors uniquely through
$Q/Q_0$. `annihilator_card` builds this equivalence with
`QuotientGroup.lift` and precomposition by the projection. Since
$Q/Q_0$ is finite and $\mathbb C$ has enough roots of unity,
`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` identifies its
number of characters with its order. The isomorphism
$Q/Q_0\simeq E/\operatorname{Im}(e_V)$ then gives the count
$|E/\operatorname{Im}(e_V)|$.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
