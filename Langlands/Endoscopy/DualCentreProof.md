# Characters of the integral coroot quotient

`Langlands.Endoscopy.dualCentreStatement` proves `DualCentreStatement` from
[DualTorus](DualTorus.md). Write $Y$ for the cocharacter lattice, $L$ for the
integral span of the coroots and $q:Y\to Y/L$ for the quotient map. The proof
identifies the characters in `dualCentre D` with characters of $Y/L$ by pullback
along $q$.

## Factorization and topology

`dualCentrePull_bijective` proves injectivity by testing equality on a
representative of each class. For surjectivity, view a character $\kappa$ in
the dual centre as a $\mathbb Z$-linear map from $Y$ to the additive form of
$\mathbb C^\times$. Every coroot belongs to its kernel, so `Submodule.span_le`
puts $L$ in the kernel. `Submodule.liftQ` gives a map on $Y/L$ whose
multiplicative form pulls back to $\kappa$. The proof uses the integral span $L$
without saturating it, preserving any torsion in $Y/L$.

`dualCentrePull_topology` combines the two induced topologies on the pullback
side and expands each product topology with `induced_to_pi`. Evaluation of a
pullback at $y$ is evaluation of the original character at $q(y)$. The two
infima of evaluation topologies agree by surjectivity of $q$.

## Weyl and automorphism actions

`dualAction_weyl_dualCentre` uses `RootPairing.weylGroup.induction`. The
coreflection at index $i$ sends $y$ to
$y-\alpha_i(y)\alpha_i^\vee$. Evaluating a central character at this point
divides $\kappa(y)$ by $\kappa(\alpha_i^\vee)^{\alpha_i(y)}=1$. The identity
fixes the character, and the action law gives the product step.

For a datum automorphism $a$, let $c_a$ be `a.coweightEquiv`. It takes the
coroot indexed by $i$ to the coroot indexed by `a.indexEquiv.symm i`.
Reindexing by this permutation proves `dualAction_mem_dualCentre_iff`.

The same permutation gives $c_a(L)=L$. In `dualCentre_lattice_action`,
`Submodule.Quotient.equiv` therefore induces an equivalence $\bar c_a$ of
$Y/L$. Set $\rho(a)=\bar c_a^{-1}$. The proof checks the identity and product
laws by taking inverses and evaluating on representatives, where they reduce
to $c_1=\mathrm{id}$ and $c_{ab}=c_b\circ c_a$. Thus
$\rho(a)q(y)=q(c_a^{-1}y)$. For a quotient character $\chi$, both the action
on its pullback and the pullback of $\chi\circ\rho(a)^{-1}$ take the value
$\chi(q(c_a y))$ at $y$.
