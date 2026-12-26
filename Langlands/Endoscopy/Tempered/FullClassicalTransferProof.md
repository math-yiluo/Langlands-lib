# Proof of the generic action from the full Levi character identity

The module `Langlands.Endoscopy.Tempered.FullClassicalTransferProof`
proves `FullClassicalTransferStatement` as the theorem
`fullClassicalTransfer`, in all universes of the statement and with no
further hypotheses. The scope is that of the statement: a residual group
of positive standard degree, the stated charts, full lift, geometric and
spectral transfer inputs and the scaling $u\prod_i t_i=\mathrm{idx}$.
The proof derives none of these inputs.

The proof combines four results of the Library:

* `residualFactorTransfer` (module `ResidualFactorTransferProof`), for
  orbital matches on the residual coordinate;
* `hasCycleBlock_glCycle` (module `ClassicalTransferProof`) together with
  `glCycleSource`, `leviGenericMember`, `cycleFactorTransfer` and
  `cycleNormalization`, for orbital matches on each linear coordinate;
* `classicalLeviComparison` (module `ClassicalLeviComparisonProof`), for
  the transports, their compatibility with the full extensions and the
  unit identity;
* `classicalTransfer` (module `ClassicalTransferProof`), for the
  remaining conclusions once the transports and their identity are given.

The route is internal to the Library; the statement's page gives the
sources in AGIKMS.

## An auxiliary lemma

`existsResidualMatch`. Every test $f$ on the residual group has some
value $z$ with `ResidualMatch B x D allowed s ε f z`. Let $\varphi$ be
the extension of $f$ by zero to the coset of the component
representative $\varepsilon$ (`cosetTest`). This test satisfies the
support condition `B.S.Support (B.P x) s`. The condition only concerns
the even orthogonal kind. Outside that kind the component hypothesis
`ResidualComponent` excludes the even orthogonal case, so there is
nothing to prove. In the even orthogonal case `ResidualComponent` gives
an element $e$ outside the identity component with
$\varepsilon = 1$ when $s$ lies in the plus family and $\varepsilon = e$
otherwise. In the first case $\varphi$ is the extension of $f$ by zero
and vanishes off the identity component. In the second case
$\varphi(y)$ is the extension by zero of $f$ evaluated at $e^{-1}y$. If
$y$ is in the identity component and $e^{-1}y$ were too, then $e^{-1}$
and hence $e$ would lie in the identity component. So $\varphi$
vanishes on the identity component. The hypothesis on supported tests
gives a matching sum $y$ of length one or of an allowed length. The
one-term combination with coefficient one and test $\varphi$ then
witnesses `ResidualMatch` with $z=\sum_l$ `(D.E x s).value (y l)`.

## Steps of the proof

1. *Finite order of the connected action.* The full chart `βFull`
   satisfies $\theta_0(\beta(l)) = \beta(w.\mathrm{levi}(l))$, so it
   semiconjugates `w.levi` to $\theta_0$, and also their iterates. If
   $\theta_0^{n} = \mathrm{id}$ with $n>0$, then
   $\beta(w.\mathrm{levi}^{n}(l)) = \beta(l)$. Injectivity of `βFull`
   followed by the inclusion of `NFull` gives
   $w.\mathrm{levi}^{n} = \mathrm{id}$.
2. *Residual coordinate matches.* For a test $f$ on `H r`, pull it back
   along $\beta^{-1}$ to the residual group. `existsResidualMatch` gives
   a residual match, and `residualFactorTransfer`, applied with the
   residual orbital comparisons `Fᵣ`, `Gᵣ` and the chart `δ`, gives a
   target test $g$ with $F_r(\gamma)$ of the coset test equal to
   $G_r(\gamma)$ of `pairExtension Lp Lm δ g` for every $\gamma$. The
   hypotheses expressing `O.factorSum r` through `Fᵣ` and
   `E₁.factorSum r` through `Gᵣ` turn this into
   `O.factorSum r γ f = E₁.factorSum r γ g`.
3. *Linear coordinate matches.* Let $i \ne r$. The automorphism
   $\theta_i$ is continuous: it equals the insertion `Pi.mulSingle i`
   followed by $\alpha^{-1}$, `w.levi`, $\alpha$ and evaluation at $i$.
   The first position of the cycle of $i$ shows that its width $n_i$
   occurs in `M.blocks`. The residual strong generic member hypothesis
   gives a selected index $a_0$; put $a = $ `pick a₀`. Then
   `hasCycleBlock_glCycle`, applied to the `HasCycleBlock` hypothesis of
   $a$ at $i$ with `glCycleSource`, `leviGenericMember`,
   `cycleFactorTransfer` and the tempered ECR1 hypothesis, gives the
   cycle structure `IsGLCycle` and, for every pair with `Match i f z`, a
   target test with the same factor orbital sums. By the first part of
   `cycleNormalization`, every test $f$ has some $z$ with
   `Match i f z`. Hence every test on `H i` has a target test with the
   same orbital sums.
4. *Transports and unit identity.* With these factor matches,
   `classicalLeviComparison` applies to the full data `MFull`, `NFull`,
   `βFull`, `χFull`, $\theta_0$, `ρFull`, `AFull`, `SFull`, `eFull`, the
   product charts, the target factorization and the orbital forms
   `A₀`, `D₀`, `Λ`, $u$. It gives transports $A_d$ with
   $p\,A_d = A^{\rm full}_c\,p$ for every intertwiner $p$ from $\pi_d$
   into each restricted full model, and the implication from
   $u\prod_i t_i = \mathrm{idx}$ to the identity with coefficient one.
   The scaling hypothesis therefore gives `Defines w A`, after removing
   the factor one.
5. *Uniqueness.* Let $A'$ be another family with the same compatibility,
   and let $d$ be a fixed class. Tags are onto, so $d$ is the tag of an
   occurrence $k$ of some full constituent $c$, and the corresponding
   summand of `SFull c` is equivalent to $\pi_d$ through some $b$. The
   intertwiner $j$ from $\pi_d$ to the restricted model, $b^{-1}$
   followed by the inclusion of the summand, is injective: the
   projection onto the summand followed by $b$ is a left inverse,
   because projection after inclusion is the identity (`retract`). For
   every vector $z$, compatibility gives
   $j(A'_d z) = A^{\rm full}_c(j z) = j(A_d z)$. Injectivity gives
   $A'_d z = A_d z$, so the linear maps agree.
6. *Remaining conclusions.* `classicalTransfer` applies to the same
   data, the finite order of step 1, the transports $A$ and the identity
   `Defines w A` of step 4. It gives the decrease of standard degree at
   the residual group and at every linear width, the tensor
   factorization of the transports with a scalar on the residual slot,
   the comparison with central changes of lift, strong genericity of the
   selection, preservation of the inducing Whittaker functionals,
   `FixesGeneric` on the whole fixed family, and the diagonal blocks with
   one generic occurrence of scalar one, trivial label and a nonzero
   test with operator sum one.
