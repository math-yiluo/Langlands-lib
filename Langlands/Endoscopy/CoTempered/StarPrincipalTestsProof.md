# Proof of the principal test criterion for twisted factors

`starPrincipalTests` proves `StarPrincipalTestsStatement` (module `Langlands.Endoscopy.CoTempered.StarPrincipalTests`) with the same universe parameters. The statement is a derived criterion in the setting of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix C, Lemma C.3.1 and Proposition C.4.1, pp. 170–173. There the stable sum over a tempered $L$-packet is sent by twisted transfer to the twisted character $\Theta_{\tilde\pi_\phi}$ by (ECR1), and the twisted Jacquet calculation $\tilde D^{(k)}(\tilde\pi_\phi)=\epsilon(\phi)\,\tilde\pi_{\phi_0}$, $\tilde D^{(k+1)}(\tilde\pi_\phi)=0$ is compared with the classical side through the commutative diagram of transfer and Jacquet functors. In the formal statement the twisted calculation is a hypothesis (`Calculation`), and `MixedStableFixedStatement` is an explicit premise. The proof constructs the factor from these two inputs; it does not prove the twisted calculation or `MixedStableFixedStatement`.

Throughout, $B$ is the packet table `L.table K`, $D$ is `L.transfer K`, $F=\mathrm{jac}(\rho,d)$, and for a key $x$ the vector $v_x$ (`vec B x`) is the unsigned packet sum $\sum_j [\pi_j]$ over the occurrences $j$ of the packet at $x$, placed in the fiber of the disjoint union of the irreducibles over the group $H_x$ of $x$. Let $k$ be the number of occurrences of the label $(\rho,d)$ at $x$.

## Step 1: invariance under the simultaneous determinant twist

The private lemma `fixed` shows that if $H_x$ lies in the scope of the tests $A$ and `EvenAction` holds at $x$, then $v_x$ is fixed by `MixedStable.change A.δ`, the simultaneous determinant twist of the tests. It suffices to find a permutation $e$ of the occurrences with $\delta_{H_x}(\pi_j)=\pi_{e(j)}$ for all $j$, where $\delta_{H_x}$ is the determinant twist `A.δ` at $H_x$; reindexing the finite sum along $e$ then gives the invariance. Because $H_x$ is in scope, the characters of the irreducibles of $H_x$ are linearly independent (`A.independent`), so two irreducibles with the same character on every test are equal.

- **Full even orthogonal group.** `EvenAction` provides a determinant twist $d$ of $H_x$ together with a `PacketAction`: a permutation $e$ of the occurrences with $\pi_{e(j)}=d(\pi_j)$. Split an arbitrary test as $f=f_0+f_1$ with $f_i$ supported on the component of parity $i$ (`ComponentTests.split`, available since $H_x$ is in scope). The trace formulas of the two determinant twists give
  $$\Theta_{\delta(\pi)}(f)=\eta(0)\,\Theta_\pi(f_0)+\eta(1)\,\Theta_\pi(f_1)=\Theta_{d(\pi)}(f),$$
  with $\eta$ the parity character `parityCharacter` of $\mathbb Z/2$. Hence $\delta_{H_x}(\pi_j)=d(\pi_j)=\pi_{e(j)}$ by independence.
- **Every other group.** The spectrum's `connected` field places every point of $H_x$ in the identity component, so every test lies on component $0$, where the parity character is $1$. The trace formula gives $\Theta_{\delta(\pi)}=\Theta_\pi$, so $\delta_{H_x}$ fixes every irreducible by independence, and the identity permutation suffices.

## Step 2: fixed endpoints

The private lemma `endpoint` shows that a tempered key $x$ with degree at most that of $G$, at which `EvenAction` holds and which satisfies `Matches` for a twisted vector $u$, gives `MixedStable.FixedEndpoint A D x u`. Writing the key as $G'$ with parameter $\varphi$, the hypothesis `ComponentTemperedInput` at $(G',\varphi)$ gives `LocalSystem.Character`, which contains `Paired` (in particular `Presents`) and the first endoscopic character relation `ECR1`. Since $x$ is tempered and presented by the table, `PacketTable.sArthur_eq_zero` makes the Arthur element vanish. The scope, grading, principal-matching and vanishing conditions are those of `Matches`, and invariance is Step 1.

## Step 3: the span of the two orbits

The private lemma `generated` concerns the complex span $O$ of $\{F_{\mathbb C}^n v_x, F_{\mathbb C}^n v_y : n\ge 0\}$ (`orbit B F x y`), with $F_{\mathbb C}$ the complex extension `complexEnd F`. It contains $v_x$ and $v_y$ (exponent $0$). It is $F_{\mathbb C}$-invariant: on generators $F_{\mathbb C}(F_{\mathbb C}^n v)=F_{\mathbb C}^{n+1}v$, and the property extends to the span by induction on span membership. It is contained in every $F_{\mathbb C}$-invariant submodule containing $v_x$ and $v_y$: such a submodule contains every $F_{\mathbb C}^n v_x$ and $F_{\mathbb C}^n v_y$ by induction on $n$.

## Step 4: assembling the factor

Apply the premise `MixedStableFixedStatement` once to the tests of the calculation $C$. It gives an $F_{\mathbb C}$-invariant submodule $S$ and an injective linear map $T\colon S\to U$ with $T\circ F_{\mathbb C}=J\circ T$, together with the property that for all transfer data, every fixed endpoint $(x,w)$ has $v_x\in S$ and $T(v_x)=w$. Steps 1–2, applied at $x$ with the twisted vector $l$ and at $y$ with $m$, give $v_x,v_y\in S$ with $T(v_x)=l$ and $T(v_y)=m$. By Step 3, $O\subseteq S$.

The `StableSubspace` of the factor has domain $O$, twisted space $U$ with operator $J$, and map $T$ composed with the inclusion $O\hookrightarrow S$. This composite is injective and intertwines the restriction of $F_{\mathbb C}$ to $O$ with $J$. The two endpoint values are unchanged, so the calculation's identities $J^{(k)}l=\varepsilon m$ and $J^{(k+1)}l=0$ (where $J^{(n)}$ is the divided power `divided J n` $=J^n/n!$) become the factor's `top` and `above` fields after substitution. The remaining fields are the given keys, temperedness, degree bounds, family, label $(\rho,d)$, the occurrence set of the label at $x$ and the sign condition of $C$. Each of the seven equalities in the conclusion holds by reflexivity; in particular the domain of the factor is exactly $O$.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
