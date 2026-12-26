# Proof of the component index formula and the connected action

The module `Langlands.Endoscopy.Tempered.RatioClassicalTransferProof`
proves `RatioClassicalTransferStatement` as the theorem
`ratioClassicalTransfer`. It holds in all universes of the statement and
needs no further hypotheses. The scope is that of the statement. The
residual group has positive degree. The rational orbital covers with a
common ratio \(q_\xi p_0 = p_\xi q_0\) are given, and so are the finite
paired realizations above the generic inducing classes. The proof
derives none of these inputs.

The proof combines three results of the Library:

* `fullOrbitMatching` (module `FullOrbitMatching`), which turns the two
  families of rational product covers into distributions on the full
  source and target with a common orbital functional;
* `positivePairing` (module `PositivePairing`), which rescales a full
  character identity by a positive real and contains the rigidity
  argument for a finite paired occurrence;
* `fullClassicalTransfer` (module `FullClassicalTransferProof`), which
  gives the connected transport and the generic conclusions once the
  source multiplier \(u\) satisfies \(u\prod_i t_i = s\).

The route is internal to the Library. The statement's page gives the
source in AGIKMS.

Throughout, write \(t=\prod_i t_i\) for the product of the target
normalization factors and \(s\) for the kind index of the residual
group (`idx` in the Lean code).

## Two arithmetic lemmas

* `ratioDegree`. If \(0<p\) and \((q/p)\,t = s\) holds in \(\mathbb C\)
  for natural numbers \(p,q,t,s\), with \(q/p\) computed in
  \(\mathbb R\), then \(qt = ps\) in \(\mathbb N\). One clears the
  denominator in \(\mathbb C\) and casts back.
* `ratioAt`. If \(0<p_0\), \(q p_0 = p q_0\) and \(q_0 t = p_0 s\),
  then \(qt = ps\). Both sides of the goal multiplied by \(p_0\) equal
  \(p q_0 t = p p_0 s\), and one cancels \(p_0\).

## The main argument

1. **Auxiliary orbital matching.** Define auxiliary target degrees
   \(a_i\) with \(a_r = p_0\) and \(a_i = 1\) for \(i\neq r\). Their
   product is \(p_0\), so the common-ratio hypothesis
   \(q_\xi p_0 = p_\xi q_0\) is the degree relation that
   `fullOrbitMatching` needs, with \(q_0\) as source index and the
   \(a_i\) as target degrees. It gives source distributions \(A_\xi\)
   equal to the full source forms `(S ξ).value`, target distributions
   \(D_\xi\) equal to `(T ξ).value`, and a functional \(\Lambda_\xi\).
   The \(A_\xi\) depend only on the restriction of a test function to
   the open subgroup `NFull`. On the connected tests \(\mathrm{src}\,f\)
   one has \(A_\xi(\mathrm{src}\,f) = (q_0/p_0)\,\Lambda_\xi(\ldots)\), and
   \(D_\xi(\mathrm{tgt}\,g) = \Lambda_\xi(\ldots)\). Since
   \(A_\xi\) and \(D_\xi\) are the forms `S ξ` and `T ξ`, the hypothesis
   on the full character identity gives that identity whenever
   \(A_\xi f = D_\xi g\) for all \(\xi\).

2. **Rescaling.** The kind index \(s\) is positive in each of its
   cases. Apply `positivePairing` to the full extensions `AFull`, the
   distributions \(A_\xi, D_\xi\), the numbers \(s\) and \(t\), and the
   positive real \(u = q_0/p_0\). With \(c = ut/s\) this gives:
   * extensions \(B_c = c^{-1}\,\mathrm{AFull}_c\);
   * source distributions \(F'_\xi = c^{-1}A_\xi\);
   * a complex number \(v\) with \(vt = s\), such that
     \(A_\xi f = u z\) implies \(F'_\xi f = v z\).

   The rescaled data still satisfy the full character identity, and
   `positivePairing` also states the rigidity property used in step 5.

3. **Connected transport.** The distributions \(F'_\xi\) inherit the
   restriction property from \(A_\xi\). On connected tests they satisfy
   \(F'_\xi(\mathrm{src}\,f) = v\,\Lambda_\xi(\ldots)\), and \(vt = s\).
   Hence `fullClassicalTransfer` applies to the extensions \(B\), the
   distributions \(F'_\xi, D_\xi\), the functionals \(\Lambda_\xi\) and
   the multiplier \(v\). All other hypotheses are passed on unchanged.
   It gives a connected transport \(A\) with
   \(p(A_d z) = B_c(p z)\) for every intertwiner \(p\) from the class
   \(d\) into a restriction `RFull c`. It also gives the uniqueness of
   \(A\) for this property and the connected identity `Defines w A`.
   Applied to the given Jacquet cell, normalized maps, splittings and
   regularity hypotheses, it gives all the remaining connected and
   induced conclusions of the statement.

4. **A finite paired occurrence.** The strong genericity conclusion
   gives a selected index \(a\) whose class `π (pick a)` has a
   nontrivial space of Whittaker functionals. By hypothesis there are an
   occurrence \(c\) and an index \(k\) with `tag c k = pick a` and a
   `FinitePairedAction` realization of \(\mathrm{AFull}_c\). Let \(b\)
   be an equivalence from the \(k\)-th summand of the splitting
   `SFull c` to `π (pick a)`. The map \(j\) is the inverse of \(b\)
   followed by the inclusion of that summand. It is injective, because
   the projection of the summand followed by \(b\) is a left inverse.
   The splitting's retraction property gives this. Pick a nonzero
   Whittaker functional \(\omega\) on `π (pick a)`. The connected
   transport fixes it.

5. **Rigidity.** We have \(j(A z) = B_c(j z)\) from step 3. The rigidity
   part of `positivePairing` applied to the realization of
   \(\mathrm{AFull}_c\), to \(j\), to \(A_{\mathrm{pick}\,a}\) and to
   \(\omega\) gives \(ut = s\) in \(\mathbb C\) and
   \(B_{c'} = \mathrm{AFull}_{c'}\) as linear maps for every occurrence
   \(c'\). By `ratioDegree`, \(ut = s\) with \(u = q_0/p_0\) becomes
   \(q_0 t = p_0 s\), the first index equation. By `ratioAt` with
   \(q_\xi p_0 = p_\xi q_0\) it gives \(q_\xi t = p_\xi s\) for every
   \(\xi\), the second index equation.

6. **Back to the original operators.** Rewriting \(B_{c'}\) as
   \(\mathrm{AFull}_{c'}\) turns the compatibility and uniqueness of
   step 3 into compatibility with the original full extensions and
   uniqueness among transports compatible with them. The identity
   `Defines w A` and the conclusions obtained in step 3 concern the same
   transport \(A\). They complete the statement.
