# Smooth elliptic transfer for SL₂

Let $F$ be a nontrivially normed proper field of characteristic zero and
$d$ nonsquare. Write $T$ for the norm-one torus of $F(\sqrt d)$. Assume
`LocalClasses d`, a nonnorm $u$, and a continuous nonarchimedean absolute
value $v$ agreeing with the additive Haar modulus on units. For Haar measures
$\mu$ on $\mathrm{SL}_2(F)$ and $dt$ on $T$, a pinning parameter $t\in F^\times$
and scalar $L\in\mathbb C$, `smoothTransfer` is a complex linear map
$$
 C_c^\infty(\mathrm{SL}_2(F))\longrightarrow C_c^\infty(T).
$$
All tests are allowed, including those nonzero on matrices of trace $\pm2$.
The regular formula uses the [factor convention](Factors.md) for the
elliptic orbital difference in Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, pp. 58–59, (2.5.1). In particular $L$ is left free.
The construction from the group integral permits a general measure $dt$,
with Haar and compatibility used for the quotient interpretation.

* `smoothTransfer_apply` gives the [regular orbital formula](RegularTransfer.md).
  The map agrees on `regularSource` with [the earlier transfer](SchwartzTransfer.md),
  is independent of the nonnorm $u$, and is invariant under inversion.
* `transfers_iff_eq_smoothTransfer` characterizes the output as the unique
  Schwartz–Bruhat function satisfying `Transfers` for any compatible family
  of orbital measures. `exists_smoothTransfer` supplies a single such family
  for all inputs when $dt$ is Haar on the Borel torus.
* For $L^2=\kappa(-1)$ the genuine lift satisfies `TransfersRoot`. Its
  auxiliary comparison satisfies `TransfersAuxiliary` for characters
  $\rho,\chi,\theta$ and $s\in F^\times$ with `IsChi d χ` and
  $\operatorname{rootParameter}(\chi,x)\theta(\operatorname{hilbertMap}(x))=1$
  for every $x\in F(\sqrt d)^\times$. These are the [regular pointwise
  equations](Transfer.md) on all lifts.

The proof applies [unique extension](TorusExtension.md) to the
[constant regular germ](TransferGerm.md) around every torus point. Uniqueness
transports linearity and independence from the regular formula. Inversion
preserves the regular locus, so continuity and density give invariance
everywhere. Finally the group-to-quotient comparison identifies the regular
restriction with `Transfers`, and the two lift comparisons give the other
equations. This constructs the singular values by extension without imposing
any orbital formula at those points.
