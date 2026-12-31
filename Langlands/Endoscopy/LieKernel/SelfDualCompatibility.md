# Compatible Cartan identifications from isometries

The module `Langlands.Endoscopy.LieKernel.SelfDualCompatibility` proves that an isometry of
regular centralizers satisfies [`CompatibleAt`](Analysis.md) when both kernels use self-dual
Cartan measures in the exponential charts.

Let $F$ be a nonarchimedean local field, $G,H$ affine group schemes locally of finite type
over $F$, $\psi$ a unitary additive character, and $P,Q$ [kernel data](Comparison.md) on
$\mathfrak g(F)$ and $\mathfrak h(F)$ with pairings $B_P, B_Q$. For $x\in\mathfrak g(F)$ the
measure `P.dZ x` is the self-dual measure of the bicharacter
$(v,w)\mapsto\psi(B_P(v,w))$ on the centralizer $\mathfrak t_x$ (`Cartan G x`).

## Statements

- If $B_P$ restricts to a nondegenerate form on $\mathfrak t_x$, then
  `SelfDualCompatibility.dZ_isAddHaarMeasure` shows that `P.dZ x` is an additive Haar measure.
- Let $B_P$ and $B_Q$ restrict nondegenerately to
  $\mathfrak t_x$ and $\mathfrak t_y$. Let $e:\mathfrak t_x\to\mathfrak t_y$ be an
  $F$-linear equivalence with $B_Q(ev,ew)=B_P(v,w)$. Then `SelfDualCompatibility.map_dZ`
  gives $e_*(\texttt{P.dZ}\,x)=\texttt{Q.dZ}\,y$.
- Let $x,y$ be regular with these
  nondegeneracy hypotheses. Suppose `P.dZ x` and `Q.dZ y` correspond under the exponential
  ([`CartanExponential`](Analysis.md)) to the torus measures of $P$ at $x$ and of $Q$ at $y$.
  Then `SelfDualCompatibility.compatibleAt` proves `CompatibleAt P Q x y e` for every such
  isometry $e$, with `P.dZ x` as the Lie measure in that definition.

## Proof

Restrictions of the symmetric forms $B_P, B_Q$ are symmetric. On the finite-dimensional
centralizers with their module topology, a nondegenerate symmetric form gives a self-dual
bicharacter (`isSelfDualBicharacter_pairingCharacter`), so the self-dual measure is an
additive Haar measure (`isAddHaarMeasure_selfDualMeasure`). This is the first statement.

The second statement is `map_selfDualMeasure_pairing_of_modulus_eq_one` with the identity as
the change of pairing, whose determinant has Haar modulus one. An isometry carries the
bicharacter of $B_P$ to that of $B_Q$. Double Fourier inversion therefore transports, and
the self-dual measure is the unique Haar measure with this inversion property.

For the third statement, the form clause of `CompatibleAt` is the isometry hypothesis.
Take the Lie measure to be `P.dZ x`. It is Haar by the first statement, and corresponds to
the torus measure of $P$ by hypothesis. By the second statement its image under $e$ is
`Q.dZ y`, which corresponds to the torus measure of $Q$ by hypothesis.

This is the observation in J.-L. Waldspurger, *Le lemme fondamental implique le transfert*
(1997), §1.1 pp. 153–154 and §2.5 p. 162. Once the torus measures are normalized by the
self-dual measures of the restricted forms, the identifications of Cartan subalgebras
preserving the forms also match the measures.
