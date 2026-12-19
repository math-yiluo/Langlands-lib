# From the regular comparisons to the strong packet conjecture

`Langlands.Endoscopy.Generic.genericInduction` proves
[`InductionStatement`](Induction.md) at its full universe parameters. This is
the nonarchimedean inference of Theorem D.1.2 of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, through the argument of Appendix D.3. The proof combines
two theorems of the Library: `component`, which proves
[`ComponentStatement`](Component.md), and `regularTest`, which proves
[`RegularTestStatement`](RegularTest.md).

Write $N_a$ for the existence of a nonzero $(U,\chi)$-equivariant linear form
on the member $\pi_a$ of the packet $Q$, where $(U,\chi)$ represents the
Whittaker datum $w$. The conclusion `SmoothConjecture w Q` is `Strong` for
these properties and the pairing values of the labels $\rho_a$ of the packet.

**Reduction to equation (†).** Apply `component` to the labels $\rho_a$ of
`Q.pairing`. They are irreducible, pairwise inequivalent by
`Q.pairing.distinct`, and there is more than one of them by hypothesis.
What remains is `OffIdentity`: for every nonidentity element $a$ of the
component group $S$,
$$
\sum_{b}\mathbf 1_{N_b}\,\chi_{\rho_b}(a)=1 .
$$

**A lift is proper.** Fix $a\neq 1$. The first geometric hypothesis gives a
semisimple element $x$ of the centralizer with image $a$. Suppose the
connected centralizer `P.endoscopicDual x` were the whole dual group. Every
element $y$ of the dual group then lies in the connected component of $1$ in
the set of elements of the dual group commuting with $x$; in particular $y$
commutes with $x$. So $x\cdot 1^{-1}=x$ centralizes the dual group, and
taking $1$ as the element of the identity component in the kernel description
`C.kernel` shows that $x$ maps to $1$, contrary to $a\neq 1$. Hence
`P.Proper x`.

**The regular comparison at the lift.** The second geometric hypothesis gives
a realization $D$ in `realized x`, and the analytic hypothesis gives a
`Comparison` $A$ for it, consisting of a finite set $R$ of regular orbits, a
Whittaker datum on the lower group for each $r\in R$ and a `RegularTest`.
Apply `regularTest` to $A$ with the following data:

* the weights $c_b$ are the pairing values $\chi_{\rho_b}$ at `C.proj x`,
  the image of $x$, which equals $a$ (the goal is rewritten accordingly);
* the endoscopic pairings $d_r$ are the values of the labels
  `D.labels (A.datum r)` at the datum assigned to $r$, and the identity weights
  $t$ are `D.stable`; their agreement at the identity is `D.degree`;
* the strong conjecture for the lower packet at each assigned datum is the
  instance of `LowerStrong` at that datum, applied to the relabelled packet;
* the identity of distributions on matching tests is `ECR2` for $D$.

`regularTest` returns exactly the required sum at $a$. This supplies the last
hypothesis of `component`, whose conclusion is the statement: a unique member
with $N_a$ exists and its label has trivial character.
